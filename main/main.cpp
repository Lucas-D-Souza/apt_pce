#include <algorithm>
#include <atomic>
#include <cctype>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <dirent.h>
#include <string>
#include <sys/stat.h>
#include <vector>

#include "esp_attr.h"
#include "esp_heap_caps.h"
#include "esp_log.h"
#include "esp_timer.h"
#include "freertos/FreeRTOS.h"
#include "freertos/task.h"
#include "lvgl.h"

#include "apt_splash.hpp"
#include "emu_hal.hpp"

extern "C" {
#include "pce-go.h"
#include "psg.h"
}

namespace {

constexpr const char *kTag       = "AptPCE";
constexpr const char *kRomDir    = "/sdcard/roms/pce";
constexpr const char *kSaveDir   = "/sdcard/saves/pce";
constexpr uint32_t    kAudioRate = 22050;

// Geometria Retrato: 320x280 (coordenadas pares para CO5300)
constexpr int kDstW       = 320;
constexpr int kDstH       = 280;
constexpr int kSliceDstH  = 20;
constexpr int kSliceCount = kDstH / kSliceDstH; // 14 fatias
constexpr int kVideoX     = 44;
constexpr int kVideoY     = 44;

// Geometria Paisagem: 448x392 (1,75x exato para 256x224, 90° anti-horario, botoes no topo)
// Reaproveita os mesmos buffers DMA (392 * 14 = 5488 px <= 320 * 20 = 6400 px)
constexpr int kLandW       = 448; // 256 * 7 / 4 (ao longo de py fisico)
constexpr int kLandH       = 392; // 224 * 7 / 4 (ao longo de px fisico)
constexpr int kLandPxStart = 8;   // 8..400 (par)
constexpr int kLandPyStart = 26;  // 26..474 (par)
constexpr int kLandSlicePy = 14;  // 2 grupos de 7 linhas fisicas (par)
constexpr int kLandSlices  = kLandW / kLandSlicePy; // 32 fatias
constexpr int kMaxEffH     = 224;
constexpr int kMaxLandCols = 16;  // w<=352 e slice=14 -> span <= 12 colunas

static constexpr uint8_t kMap7to4[7] = {0, 0, 1, 2, 2, 3, 3};

struct RomEntry {
    std::string filename;
    std::string display_name;
    std::string full_path;
};

// Paleta, LUTs e buffer de transposicao em DRAM (evita cache thrashing na PSRAM)
DRAM_ATTR uint16_t s_pal_be[256]                     = {};
DRAM_ATTR uint16_t s_xmap[kDstW]                     = {};
DRAM_ATTR uint16_t s_ymap[kDstH]                     = {};
DRAM_ATTR uint16_t s_land_xmap[kLandW]               = {};
DRAM_ATTR uint16_t s_land_ymap[kLandH]               = {};
DRAM_ATTR uint8_t  s_land_cols[kMaxLandCols][kMaxEffH] = {};

uint8_t  *s_raw_vidbuf = nullptr; // Inclui margem de 16 bytes antes/depois (PSRAM)
uint8_t  *s_pce_vidbuf = nullptr; // Aponta para s_raw_vidbuf + 16
uint16_t *s_dma_buf[2] = {nullptr, nullptr};
int       s_dma_idx    = 0;

int s_src_w    = 0;
int s_src_h    = 0;
int s_cached_w = 0;
int s_cached_h = 0;

// Estado do emulador
std::vector<RomEntry> s_roms;
std::string           s_cur_rom_base;
std::atomic<int>      s_volume_pct{75};
bool                  s_pce_inited = false;

std::atomic<bool>     s_running{false};
std::atomic<bool>     s_paused{false};
std::atomic<bool>     s_landscape{false};
std::atomic<bool>     s_emu_is_paused{false};
std::atomic<bool>     s_clear_screen_req{false};
std::atomic<bool>     s_exit_game{false};
std::atomic<bool>     s_exit_factory{false};
std::atomic<bool>     s_menu_req{false};
std::atomic<bool>     s_resume_req{false};
std::atomic<bool>     s_reset_req{false};
std::atomic<int>      s_launch_idx{-1};
std::atomic<uint8_t>  s_pad_state{0};

TaskHandle_t          s_emu_task   = nullptr;
TaskHandle_t          s_audio_task = nullptr;
TaskHandle_t          s_input_task = nullptr;

// Timing do osd_vsync
int64_t  s_next_frame_us     = 0;
int      s_consecutive_skips = 0;
bool     s_draw_frame        = true;
uint32_t s_yield_ctr         = 0;

// Objetos LVGL
lv_obj_t *s_scr_menu       = nullptr;
lv_obj_t *s_scr_play       = nullptr;
lv_obj_t *s_pause_ov       = nullptr;
lv_obj_t *s_lbl_menu_sub   = nullptr;
lv_obj_t *s_lbl_menu_ctrl  = nullptr;
lv_obj_t *s_lbl_menu_pair  = nullptr;
lv_obj_t *s_lbl_vol        = nullptr;
lv_obj_t *s_lbl_pause_ctrl = nullptr;
lv_obj_t *s_lbl_status     = nullptr;

// ============================================================
// UTILITARIOS DE ARQUIVOS, PALETA E LABELS
// ============================================================
void ensure_dir(const char *path)
{
    struct stat st = {};
    if (stat(path, &st) != 0) mkdir(path, 0777);
}

bool has_pce_ext(const std::string &name)
{
    size_t dot = name.find_last_of('.');
    if (dot == std::string::npos) return false;
    std::string ext = name.substr(dot);
    for (char &c : ext) c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
    return (ext == ".pce" || ext == ".sgx");
}

std::string strip_ext(const std::string &name)
{
    size_t pos = name.find_last_of('.');
    return (pos == std::string::npos) ? name : name.substr(0, pos);
}

std::string make_save_path(const char *ext)
{
    return std::string(kSaveDir) + "/" + s_cur_rom_base + ext;
}

void scan_roms(void)
{
    s_roms.clear();
    if (!emu_hal::sd_is_mounted()) return;

    ensure_dir("/sdcard/roms");
    ensure_dir(kRomDir);
    ensure_dir("/sdcard/saves");
    ensure_dir(kSaveDir);

    DIR *dir = opendir(kRomDir);
    if (!dir) return;

    struct dirent *ent = nullptr;
    while ((ent = readdir(dir)) != nullptr) {
        if (ent->d_name[0] == '.') continue;
        std::string fname = ent->d_name;
        if (!has_pce_ext(fname)) continue;
        RomEntry r;
        r.filename     = fname;
        r.display_name = strip_ext(fname);
        r.full_path    = std::string(kRomDir) + "/" + fname;
        s_roms.push_back(std::move(r));
    }
    closedir(dir);

    std::sort(s_roms.begin(), s_roms.end(), [](const RomEntry &a, const RomEntry &b) {
        return a.display_name < b.display_name;
    });
    ESP_LOGI(kTag, "Encontradas %u ROMs em %s", (unsigned)s_roms.size(), kRomDir);
}

void build_pce_palette(void)
{
    uint16_t *pal = static_cast<uint16_t *>(PalettePCE(16));
    if (!pal) return;
    for (int i = 0; i < 256; i++) {
        uint16_t c = pal[i];
        s_pal_be[i] = static_cast<uint16_t>((c >> 8) | (c << 8));
    }
    free(pal);
}

void update_menu_ctrl_labels(void)
{
    bool en   = emu_hal::ext_pad_is_enabled();
    bool conn = emu_hal::ext_pad_is_connected();
    bool pair = emu_hal::ext_pad_is_pairing();

    if (s_lbl_menu_sub) {
        const char *cst = pair ? "Pareando..." : (conn ? "Ctrl OK" : (en ? "Aguard. Ctrl" : "Touch"));
        lv_label_set_text_fmt(s_lbl_menu_sub, "%s  |  Bat: %u%%",
                              cst, (unsigned)emu_hal::get_battery_percent());
    }
    if (s_lbl_menu_ctrl) {
        lv_label_set_text(s_lbl_menu_ctrl, en ? "Ctrl Ext: ON" : "Ctrl Ext: OFF");
    }
    if (s_lbl_menu_pair) {
        lv_label_set_text(s_lbl_menu_pair, pair ? "Pareando..." : "Parear");
    }
}

void update_pause_ctrl_label(void)
{
    if (!s_lbl_pause_ctrl) return;
    const char *st = emu_hal::ext_pad_is_pairing() ? "Pareando..."
                   : (emu_hal::ext_pad_is_connected() ? "OK"
                   : (emu_hal::ext_pad_is_enabled() ? "ON" : "OFF"));
    lv_label_set_text_fmt(s_lbl_pause_ctrl, "Ctrl Ext: %s (Toque p/ Parear)", st);
}

// ============================================================
// PIPELINE DE VIDEO: RETRATO (320x280) E PAISAGEM (448x392)
// ============================================================
void rebuild_scale_lut(int w, int h)
{
    if (w < 160) w = 256;
    if (w > 352) w = 352;
    if (h < 160) h = 224;
    if (h > XBUF_HEIGHT) h = XBUF_HEIGHT;

    s_cached_w = w;
    s_cached_h = h;

    int eff_h  = (h > kMaxEffH) ? kMaxEffH : h;
    int crop_y = (h - eff_h) / 2;

    // Retrato 320x280
    for (int dx = 0; dx < kDstW; dx++) {
        s_xmap[dx] = static_cast<uint16_t>((dx * w) / kDstW);
    }
    for (int dy = 0; dy < kDstH; dy++) {
        s_ymap[dy] = static_cast<uint16_t>(crop_y + (dy * eff_h) / kDstH);
    }

    // Paisagem 448x392
    for (int lx = 0; lx < kLandW; lx++) {
        s_land_xmap[lx] = static_cast<uint16_t>((lx * w) / kLandW);
    }
    for (int ly = 0; ly < kLandH; ly++) {
        s_land_ymap[ly] = static_cast<uint16_t>((ly * eff_h) / kLandH);
    }
}

inline void IRAM_ATTR expand_line_256_to_320(const uint8_t *src, uint16_t *dst)
{
    const uint16_t *pal = s_pal_be;
    for (int i = 0; i < 256; i += 4) {
        uint16_t p0 = pal[src[i + 0]];
        uint16_t p1 = pal[src[i + 1]];
        uint16_t p2 = pal[src[i + 2]];
        uint16_t p3 = pal[src[i + 3]];
        dst[0] = p0;
        dst[1] = p1;
        dst[2] = p1;
        dst[3] = p2;
        dst[4] = p3;
        dst += 5;
    }
}

inline void IRAM_ATTR expand_line_lut(const uint8_t *src, uint16_t *dst)
{
    const uint16_t *pal  = s_pal_be;
    const uint16_t *xmap = s_xmap;
    for (int dx = 0; dx < kDstW; dx++) {
        dst[dx] = pal[src[xmap[dx]]];
    }
}

void pce_blit_portrait(void)
{
    const bool fast_256 = (s_cached_w == 256);

    for (int slice = 0; slice < kSliceCount; slice++) {
        uint16_t *out = s_dma_buf[s_dma_idx];
        s_dma_idx ^= 1;

        int dy_base = slice * kSliceDstH;
        int prev_sy = -1;
        uint16_t *dst_row = out;

        for (int r = 0; r < kSliceDstH; r++) {
            int sy = s_ymap[dy_base + r];
            if (sy == prev_sy && r > 0) {
                memcpy(dst_row, dst_row - kDstW, kDstW * sizeof(uint16_t));
            } else {
                const uint8_t *src_row = s_pce_vidbuf + sy * XBUF_WIDTH;
                if (fast_256) expand_line_256_to_320(src_row, dst_row);
                else          expand_line_lut(src_row, dst_row);
                prev_sy = sy;
            }
            dst_row += kDstW;
        }

        int y0 = kVideoY + dy_base;
        emu_hal::display_draw_bitmap(kVideoX, y0, kVideoX + kDstW, y0 + kSliceDstH, out);
    }
}

void IRAM_ATTR pce_blit_landscape(void)
{
    const uint16_t *pal = s_pal_be;
    int eff_h  = (s_cached_h > kMaxEffH) ? kMaxEffH : s_cached_h;
    int crop_y = (s_cached_h - eff_h) / 2;
    const uint8_t *src_origin = s_pce_vidbuf + crop_y * XBUF_WIDTH;
    const bool fast_256_224 = (s_cached_w == 256 && eff_h == 224);

    for (int slice = 0; slice < kLandSlices; slice++) {
        uint16_t *out = s_dma_buf[s_dma_idx];
        s_dma_idx ^= 1;

        int py_off  = slice * kLandSlicePy;
        int prev_sx = -1;
        uint16_t *dst_row = out;

        if (fast_256_224) {
            int sx_base = (kLandSlices - 1 - slice) * 8;

            // Transpoe 8 colunas contiguas da PSRAM para DRAM (1 acesso de cache por 8 pixels)
            const uint8_t *row_ptr = src_origin + sx_base;
            for (int y = 0; y < 224; y++) {
                s_land_cols[0][y] = row_ptr[0];
                s_land_cols[1][y] = row_ptr[1];
                s_land_cols[2][y] = row_ptr[2];
                s_land_cols[3][y] = row_ptr[3];
                s_land_cols[4][y] = row_ptr[4];
                s_land_cols[5][y] = row_ptr[5];
                s_land_cols[6][y] = row_ptr[6];
                s_land_cols[7][y] = row_ptr[7];
                row_ptr += XBUF_WIDTH;
            }

            for (int r = 0; r < kLandSlicePy; r++) {
                int lx = (kLandW - 1) - (py_off + r);
                int sx = (lx / 7) * 4 + kMap7to4[lx % 7];

                if (sx == prev_sx && r > 0) {
                    memcpy(dst_row, dst_row - kLandH, kLandH * sizeof(uint16_t));
                } else {
                    const uint8_t *col = s_land_cols[sx - sx_base];
                    uint16_t *d = dst_row;
                    for (int i = 0; i < 224; i += 4) {
                        uint16_t p0 = pal[col[i + 0]];
                        uint16_t p1 = pal[col[i + 1]];
                        uint16_t p2 = pal[col[i + 2]];
                        uint16_t p3 = pal[col[i + 3]];
                        d[0] = p0;
                        d[1] = p0;
                        d[2] = p1;
                        d[3] = p2;
                        d[4] = p2;
                        d[5] = p3;
                        d[6] = p3;
                        d += 7;
                    }
                    prev_sx = sx;
                }
                dst_row += kLandH;
            }
        } else {
            // Caminho generico para resolucoes 320/336/352 ou alturas < 224
            int lx_min = (kLandW - 1) - (py_off + kLandSlicePy - 1);
            int lx_max = (kLandW - 1) - py_off;
            int sx_min = s_land_xmap[lx_min];
            int sx_max = s_land_xmap[lx_max];
            int span   = sx_max - sx_min + 1;
            if (span > kMaxLandCols) span = kMaxLandCols;

            const uint8_t *row_ptr = src_origin + sx_min;
            for (int y = 0; y < eff_h; y++) {
                for (int c = 0; c < span; c++) {
                    s_land_cols[c][y] = row_ptr[c];
                }
                row_ptr += XBUF_WIDTH;
            }

            for (int r = 0; r < kLandSlicePy; r++) {
                int lx = (kLandW - 1) - (py_off + r);
                int sx = s_land_xmap[lx];

                if (sx == prev_sx && r > 0) {
                    memcpy(dst_row, dst_row - kLandH, kLandH * sizeof(uint16_t));
                } else {
                    int cidx = sx - sx_min;
                    if (cidx >= span) cidx = span - 1;
                    const uint8_t *col = s_land_cols[cidx];
                    for (int ly = 0; ly < kLandH; ly++) {
                        dst_row[ly] = pal[col[s_land_ymap[ly]]];
                    }
                    prev_sx = sx;
                }
                dst_row += kLandH;
            }
        }

        int py0 = kLandPyStart + py_off;
        emu_hal::display_draw_bitmap(kLandPxStart, py0,
                                     kLandPxStart + kLandH, py0 + kLandSlicePy, out);
    }
}

void pce_blit_frame(void)
{
    if (!s_pce_vidbuf || !s_dma_buf[0] || !s_dma_buf[1]) return;

    int w = (s_src_w > 0) ? s_src_w : 256;
    int h = (s_src_h > 0) ? s_src_h : 224;
    if (w != s_cached_w || h != s_cached_h) {
        rebuild_scale_lut(w, h);
    }

    if (s_landscape.load(std::memory_order_relaxed)) {
        pce_blit_landscape();
    } else {
        pce_blit_portrait();
    }
}

// ============================================================
// SINCRONIZACAO DE PAUSA E ORIENTACAO (CORE 0 <-> CORE 1)
// ============================================================
void wait_if_paused_core1(void)
{
    if (!s_paused.load(std::memory_order_acquire)) {
        s_emu_is_paused.store(false, std::memory_order_release);
        return;
    }

    while (s_paused.load(std::memory_order_acquire) &&
           s_running.load(std::memory_order_acquire)) {
        s_emu_is_paused.store(true, std::memory_order_release);
        vTaskDelay(pdMS_TO_TICKS(15));
    }

    s_emu_is_paused.store(false, std::memory_order_release);
    if (s_reset_req.exchange(false, std::memory_order_acq_rel)) {
        ResetPCE(true);
    }
    if (s_clear_screen_req.exchange(false, std::memory_order_acq_rel)) {
        emu_hal::display_clear_black();
    }
    s_next_frame_us = esp_timer_get_time();
}

void pause_emu_sync(void)
{
    s_paused.store(true, std::memory_order_release);
    if (s_emu_task) {
        int waited = 0;
        while (!s_emu_is_paused.load(std::memory_order_acquire) && waited < 500) {
            vTaskDelay(pdMS_TO_TICKS(5));
            waited += 5;
        }
        if (waited >= 500) {
            ESP_LOGW(kTag, "Timeout aguardando emu_task pausar");
        }
    }
    emu_hal::display_wait_flush();
}

void apply_orientation_surface(bool landscape, bool lvgl_already_paused)
{
    s_landscape.store(landscape, std::memory_order_relaxed);
    if (landscape) {
        if (!lvgl_already_paused) {
            emu_hal::display_pause_lvgl(true);
        }
        s_clear_screen_req.store(true, std::memory_order_release);
    } else {
        if (lvgl_already_paused) {
            emu_hal::display_pause_lvgl(false);
        }
        if (emu_hal::display_lock(300)) {
            if (s_pause_ov) lv_obj_add_flag(s_pause_ov, LV_OBJ_FLAG_HIDDEN);
            if (s_scr_play) lv_obj_invalidate(s_scr_play);
            emu_hal::display_unlock();
        }
        vTaskDelay(pdMS_TO_TICKS(35)); // Garante redesenho dos botoes touch antes de pausar o LVGL
        emu_hal::display_pause_lvgl(true);
    }
}

void set_pause_status(const char *msg)
{
    if (s_lbl_status) lv_label_set_text(s_lbl_status, msg);
}

void resume_game_from_pause(void)
{
    if (!emu_hal::display_lock(300)) return;
    if (s_pause_ov) lv_obj_add_flag(s_pause_ov, LV_OBJ_FLAG_HIDDEN);
    emu_hal::display_unlock();

    apply_orientation_surface(emu_hal::ext_pad_is_connected(), false);
    emu_hal::ext_pad_set_status("PCE", false);
    s_paused.store(false, std::memory_order_release);
}

void open_pause_menu(void)
{
    pause_emu_sync();
    emu_hal::ext_pad_set_status("PCE", true);

    emu_hal::display_pause_lvgl(false);
    if (emu_hal::display_lock(300)) {
        if (s_lbl_vol) lv_label_set_text_fmt(s_lbl_vol, "Volume: %d%%", s_volume_pct.load());
        update_pause_ctrl_label();
        set_pause_status("Jogo pausado");
        if (s_pause_ov) lv_obj_remove_flag(s_pause_ov, LV_OBJ_FLAG_HIDDEN);
        if (s_scr_play) lv_obj_invalidate(s_scr_play);
        emu_hal::display_unlock();
    }
}

// ============================================================
// TASKS: AUDIO PSG (CORE 0), TOUCH + ESP-NOW (CORE 0) E EMU (CORE 1)
// ============================================================
void audio_task_fn(void *)
{
    constexpr size_t kFrames = 256;
    int16_t buf[kFrames * 2];

    while (s_running.load(std::memory_order_relaxed)) {
        if (s_paused.load(std::memory_order_relaxed)) {
            vTaskDelay(pdMS_TO_TICKS(15));
            continue;
        }

        psg_update(buf, kFrames, 0xFF);

        int vol = s_volume_pct.load(std::memory_order_relaxed);
        if (vol <= 0) {
            memset(buf, 0, sizeof(buf));
        } else if (vol < 100) {
            for (size_t i = 0; i < kFrames * 2; i++) {
                buf[i] = static_cast<int16_t>((static_cast<int32_t>(buf[i]) * vol) / 100);
            }
        }

        emu_hal::audio_write(buf, sizeof(buf), 40);
    }

    s_audio_task = nullptr;
    vTaskDelete(nullptr);
}

void input_poll_task_fn(void *)
{
    EmuTouchPoint pts[5];
    bool prev_menu     = false;
    bool prev_ext_menu = false;

    while (s_running.load(std::memory_order_relaxed)) {
        if (emu_hal::poll_menu_hw_button()) {
            s_menu_req.store(true);
        }

        // Botoes do controle externo ESP-NOW (BACKSPACE abre/fecha pausa em qualquer modo)
        uint16_t ext = emu_hal::ext_pad_get_buttons();
        bool ext_menu = (ext & APT_BTN_MENU) != 0;
        if (ext_menu && !prev_ext_menu) {
            s_menu_req.store(true);
        }
        prev_ext_menu = ext_menu;

        if (s_paused.load(std::memory_order_relaxed)) {
            s_pad_state.store(0);
            prev_menu = false;
            vTaskDelay(pdMS_TO_TICKS(25));
            continue;
        }

        uint8_t mask = 0;
        if (ext & APT_BTN_UP)     mask |= JOY_UP;
        if (ext & APT_BTN_DOWN)   mask |= JOY_DOWN;
        if (ext & APT_BTN_LEFT)   mask |= JOY_LEFT;
        if (ext & APT_BTN_RIGHT)  mask |= JOY_RIGHT;
        if (ext & APT_BTN_B)      mask |= JOY_B;      // Botao II
        if (ext & APT_BTN_A)      mask |= JOY_A;      // Botao I
        if (ext & APT_BTN_START)  mask |= JOY_RUN;
        if (ext & APT_BTN_SELECT) mask |= JOY_SELECT;

        bool menu_hit = false;

        // No modo retrato, soma tambem os controles multi-touch na tela
        if (!s_landscape.load(std::memory_order_relaxed)) {
            uint8_t n = emu_hal::touch_read_multi(pts, 5);
            for (uint8_t i = 0; i < n; i++) {
                int tx = pts[i].x;
                int ty = pts[i].y;

                if (ty < 44) {
                    if (tx < 152)       mask |= JOY_SELECT;
                    else if (tx <= 258) menu_hit = true;
                    else                mask |= JOY_RUN;
                    continue;
                }

                if (ty >= 328) {
                    if (tx < 195) {
                        int dx = tx - 98;
                        int dy = ty - 418;
                        if (dx < -18)      mask |= JOY_LEFT;
                        else if (dx > 18)  mask |= JOY_RIGHT;
                        if (dy < -18)      mask |= JOY_UP;
                        else if (dy > 18)  mask |= JOY_DOWN;
                    } else {
                        int dbx = tx - 256, dby = ty - 444;
                        int dax = tx - 344, day = ty - 392;
                        bool hit_ii = (dbx * dbx + dby * dby) <= (50 * 50);
                        bool hit_i  = (dax * dax + day * day) <= (50 * 50);
                        if (hit_ii) mask |= JOY_B;
                        if (hit_i)  mask |= JOY_A;
                        if (!hit_ii && !hit_i) {
                            if (tx >= 300) mask |= JOY_A;
                            else           mask |= JOY_B;
                        }
                    }
                }
            }
        }

        if (menu_hit && !prev_menu) {
            s_menu_req.store(true);
        }
        prev_menu = menu_hit;
        s_pad_state.store(mask, std::memory_order_relaxed);
        vTaskDelay(pdMS_TO_TICKS(8));
    }

    s_pad_state.store(0);
    s_input_task = nullptr;
    vTaskDelete(nullptr);
}

void emu_task_fn(void *)
{
    s_next_frame_us     = esp_timer_get_time();
    s_consecutive_skips = 0;
    s_draw_frame        = true;
    s_yield_ctr         = 0;

    RunPCE();

    s_emu_is_paused.store(true, std::memory_order_release);
    emu_hal::display_wait_flush();
    s_emu_task = nullptr;
    vTaskDelete(nullptr);
}

// ============================================================
// UI LVGL: TELA DE ROMS + TELA DE JOGO + MENU DE PAUSA
// ============================================================
void make_pill_visual(lv_obj_t *parent, int x, int y, int w, int h, const char *txt, uint32_t col)
{
    lv_obj_t *box = lv_obj_create(parent);
    lv_obj_set_pos(box, x, y);
    lv_obj_set_size(box, w, h);
    lv_obj_set_style_radius(box, h / 2, 0);
    lv_obj_set_style_bg_color(box, lv_color_hex(col), 0);
    lv_obj_set_style_border_color(box, lv_color_hex(0x475569), 0);
    lv_obj_set_style_border_width(box, 1, 0);
    lv_obj_set_style_pad_all(box, 0, 0);
    lv_obj_clear_flag(box, static_cast<lv_obj_flag_t>(LV_OBJ_FLAG_SCROLLABLE | LV_OBJ_FLAG_CLICKABLE));

    lv_obj_t *l = lv_label_create(box);
    lv_label_set_text(l, txt);
    lv_obj_set_style_text_font(l, &lv_font_montserrat_14, 0);
    lv_obj_set_style_text_color(l, lv_color_white(), 0);
    lv_obj_center(l);
}

void make_round_visual(lv_obj_t *parent, int cx, int cy, int diam, const char *txt, uint32_t col)
{
    lv_obj_t *btn = lv_obj_create(parent);
    lv_obj_set_pos(btn, cx - diam / 2, cy - diam / 2);
    lv_obj_set_size(btn, diam, diam);
    lv_obj_set_style_radius(btn, LV_RADIUS_CIRCLE, 0);
    lv_obj_set_style_bg_color(btn, lv_color_hex(col), 0);
    lv_obj_set_style_border_color(btn, lv_color_hex(0xFDBA74), 0);
    lv_obj_set_style_border_width(btn, 2, 0);
    lv_obj_set_style_pad_all(btn, 0, 0);
    lv_obj_clear_flag(btn, static_cast<lv_obj_flag_t>(LV_OBJ_FLAG_SCROLLABLE | LV_OBJ_FLAG_CLICKABLE));

    lv_obj_t *l = lv_label_create(btn);
    lv_label_set_text(l, txt);
    lv_obj_set_style_text_font(l, &lv_font_montserrat_20, 0);
    lv_obj_set_style_text_color(l, lv_color_white(), 0);
    lv_obj_center(l);
}

void build_menu_screen(void)
{
    if (!emu_hal::display_lock(500)) return;

    lv_obj_t *old = s_scr_menu;
    s_scr_menu = lv_obj_create(nullptr);
    lv_obj_set_style_bg_color(s_scr_menu, lv_color_black(), 0);
    lv_obj_clear_flag(s_scr_menu, LV_OBJ_FLAG_SCROLLABLE);

    lv_obj_t *hdr = lv_label_create(s_scr_menu);
    lv_label_set_text(hdr, "PC Engine Emu");
    lv_obj_set_style_text_font(hdr, &lv_font_montserrat_20, 0);
    lv_obj_set_style_text_color(hdr, lv_color_hex(0xF97316), 0);
    lv_obj_align(hdr, LV_ALIGN_TOP_MID, 0, 12);

    s_lbl_menu_sub = lv_label_create(s_scr_menu);
    lv_obj_set_style_text_font(s_lbl_menu_sub, &lv_font_montserrat_14, 0);
    lv_obj_set_style_text_color(s_lbl_menu_sub, lv_color_hex(0x94A3B8), 0);
    lv_obj_align(s_lbl_menu_sub, LV_ALIGN_TOP_MID, 0, 38);

    // Barra compacta de controle externo (ESP-NOW)
    lv_obj_t *b_ctrl = lv_button_create(s_scr_menu);
    lv_obj_set_pos(b_ctrl, 24, 62);
    lv_obj_set_size(b_ctrl, 186, 36);
    lv_obj_set_style_radius(b_ctrl, 10, 0);
    lv_obj_set_style_bg_color(b_ctrl, lv_color_hex(0x1E293B), 0);
    lv_obj_set_style_shadow_width(b_ctrl, 0, 0);
    lv_obj_add_event_cb(b_ctrl, [](lv_event_t *) {
        emu_hal::haptic_click();
        emu_hal::ext_pad_set_enabled(!emu_hal::ext_pad_is_enabled());
        update_menu_ctrl_labels();
    }, LV_EVENT_CLICKED, nullptr);
    s_lbl_menu_ctrl = lv_label_create(b_ctrl);
    lv_obj_set_style_text_font(s_lbl_menu_ctrl, &lv_font_montserrat_14, 0);
    lv_obj_center(s_lbl_menu_ctrl);

    lv_obj_t *b_pair = lv_button_create(s_scr_menu);
    lv_obj_set_pos(b_pair, 220, 62);
    lv_obj_set_size(b_pair, 166, 36);
    lv_obj_set_style_radius(b_pair, 10, 0);
    lv_obj_set_style_bg_color(b_pair, lv_color_hex(0xC2410C), 0);
    lv_obj_set_style_shadow_width(b_pair, 0, 0);
    lv_obj_add_event_cb(b_pair, [](lv_event_t *) {
        emu_hal::haptic_click();
        emu_hal::ext_pad_start_pairing(15000);
        update_menu_ctrl_labels();
    }, LV_EVENT_CLICKED, nullptr);
    s_lbl_menu_pair = lv_label_create(b_pair);
    lv_obj_set_style_text_font(s_lbl_menu_pair, &lv_font_montserrat_14, 0);
    lv_obj_center(s_lbl_menu_pair);

    update_menu_ctrl_labels();

    lv_obj_t *list = lv_obj_create(s_scr_menu);
    lv_obj_set_size(list, 376, 326);
    lv_obj_align(list, LV_ALIGN_TOP_MID, 0, 106);
    lv_obj_set_style_bg_opa(list, LV_OPA_TRANSP, 0);
    lv_obj_set_style_border_width(list, 0, 0);
    lv_obj_set_style_pad_all(list, 4, 0);
    lv_obj_set_style_pad_row(list, 8, 0);
    lv_obj_set_flex_flow(list, LV_FLEX_FLOW_COLUMN);

    if (s_roms.empty()) {
        lv_obj_t *hint = lv_label_create(list);
        lv_label_set_text(hint,
            "Nenhuma ROM .pce encontrada.\n"
            "Copie arquivos .pce para /sdcard/roms/pce/ pelo Web Server.");
        lv_obj_set_style_text_font(hint, &lv_font_montserrat_16, 0);
        lv_obj_set_style_text_color(hint, lv_color_hex(0x94A3B8), 0);
        lv_label_set_long_mode(hint, LV_LABEL_LONG_WRAP);
        lv_obj_set_width(hint, 352);
    } else {
        for (size_t i = 0; i < s_roms.size(); i++) {
            lv_obj_t *btn = lv_button_create(list);
            lv_obj_set_size(btn, lv_pct(100), 48);
            lv_obj_set_style_radius(btn, 12, 0);
            lv_obj_set_style_bg_color(btn, lv_color_hex(0x111827), 0);
            lv_obj_set_style_border_color(btn, lv_color_hex(0x1E293B), 0);
            lv_obj_set_style_border_width(btn, 1, 0);
            lv_obj_set_user_data(btn, reinterpret_cast<void *>(i));
            lv_obj_add_event_cb(btn, [](lv_event_t *e) {
                auto idx = reinterpret_cast<size_t>(
                    lv_obj_get_user_data(static_cast<lv_obj_t *>(lv_event_get_target(e))));
                emu_hal::haptic_click();
                s_launch_idx.store(static_cast<int>(idx));
            }, LV_EVENT_CLICKED, nullptr);

            lv_obj_t *l = lv_label_create(btn);
            lv_label_set_text(l, s_roms[i].display_name.c_str());
            lv_obj_set_style_text_font(l, &lv_font_montserrat_16, 0);
            lv_obj_set_style_text_color(l, lv_color_white(), 0);
            lv_label_set_long_mode(l, LV_LABEL_LONG_DOT);
            lv_obj_set_width(l, 336);
            lv_obj_align(l, LV_ALIGN_LEFT_MID, 6, 0);
        }
    }

    lv_obj_t *btn_exit = lv_button_create(s_scr_menu);
    lv_obj_set_size(btn_exit, 316, 44);
    lv_obj_align(btn_exit, LV_ALIGN_BOTTOM_MID, 0, -24);
    lv_obj_set_style_radius(btn_exit, 12, 0);
    lv_obj_set_style_bg_color(btn_exit, lv_color_hex(0x334155), 0);
    lv_obj_add_event_cb(btn_exit, [](lv_event_t *) {
        s_exit_factory.store(true);
    }, LV_EVENT_CLICKED, nullptr);
    lv_obj_t *el = lv_label_create(btn_exit);
    lv_label_set_text(el, LV_SYMBOL_LEFT " Voltar ao Factory OS");
    lv_obj_set_style_text_font(el, &lv_font_montserrat_16, 0);
    lv_obj_center(el);

    lv_screen_load(s_scr_menu);
    if (old) lv_obj_delete(old);
    emu_hal::display_unlock();
}

void build_play_screen(void)
{
    if (!emu_hal::display_lock(500)) return;

    lv_obj_t *old = s_scr_play;
    s_scr_play = lv_obj_create(nullptr);
    lv_obj_set_style_bg_color(s_scr_play, lv_color_black(), 0);
    lv_obj_clear_flag(s_scr_play, LV_OBJ_FLAG_SCROLLABLE);

    // Moldura fina ao redor da janela 320x280
    lv_obj_t *frame = lv_obj_create(s_scr_play);
    lv_obj_set_pos(frame, kVideoX - 2, kVideoY - 2);
    lv_obj_set_size(frame, kDstW + 4, kDstH + 4);
    lv_obj_set_style_bg_color(frame, lv_color_black(), 0);
    lv_obj_set_style_border_color(frame, lv_color_hex(0x334155), 0);
    lv_obj_set_style_border_width(frame, 1, 0);
    lv_obj_set_style_radius(frame, 0, 0);
    lv_obj_clear_flag(frame, static_cast<lv_obj_flag_t>(LV_OBJ_FLAG_SCROLLABLE | LV_OBJ_FLAG_CLICKABLE));

    // Barra superior: SELECT | MENU | RUN
    make_pill_visual(s_scr_play, 50,  10, 96, 28, "SELECT", 0x1E293B);
    make_pill_visual(s_scr_play, 157, 10, 96, 28, "MENU",   0xC2410C);
    make_pill_visual(s_scr_play, 264, 10, 96, 28, "RUN",    0x1E293B);

    // D-Pad visual ampliado (centro 98, 418)
    lv_obj_t *dp_h = lv_obj_create(s_scr_play);
    lv_obj_set_pos(dp_h, 98 - 66, 418 - 22);
    lv_obj_set_size(dp_h, 132, 44);
    lv_obj_set_style_radius(dp_h, 8, 0);
    lv_obj_set_style_bg_color(dp_h, lv_color_hex(0x1E293B), 0);
    lv_obj_set_style_border_color(dp_h, lv_color_hex(0x475569), 0);
    lv_obj_set_style_border_width(dp_h, 2, 0);
    lv_obj_clear_flag(dp_h, static_cast<lv_obj_flag_t>(LV_OBJ_FLAG_SCROLLABLE | LV_OBJ_FLAG_CLICKABLE));

    lv_obj_t *dp_v = lv_obj_create(s_scr_play);
    lv_obj_set_pos(dp_v, 98 - 22, 418 - 66);
    lv_obj_set_size(dp_v, 44, 132);
    lv_obj_set_style_radius(dp_v, 8, 0);
    lv_obj_set_style_bg_color(dp_v, lv_color_hex(0x1E293B), 0);
    lv_obj_set_style_border_color(dp_v, lv_color_hex(0x475569), 0);
    lv_obj_set_style_border_width(dp_v, 2, 0);
    lv_obj_clear_flag(dp_v, static_cast<lv_obj_flag_t>(LV_OBJ_FLAG_SCROLLABLE | LV_OBJ_FLAG_CLICKABLE));

    // Botoes II e I no estilo PC Engine / TurboGrafx-16
    make_round_visual(s_scr_play, 256, 444, 70, "II", 0xC2410C);
    make_round_visual(s_scr_play, 344, 392, 70, "I",  0xEA580C);

    // Overlay de Pausa
    s_pause_ov = lv_obj_create(s_scr_play);
    lv_obj_set_size(s_pause_ov, 350, 416);
    lv_obj_center(s_pause_ov);
    lv_obj_set_style_bg_color(s_pause_ov, lv_color_hex(0x0F172A), 0);
    lv_obj_set_style_border_color(s_pause_ov, lv_color_hex(0xF97316), 0);
    lv_obj_set_style_border_width(s_pause_ov, 2, 0);
    lv_obj_set_style_radius(s_pause_ov, 18, 0);
    lv_obj_set_style_pad_all(s_pause_ov, 10, 0);
    lv_obj_set_style_pad_row(s_pause_ov, 6, 0);
    lv_obj_set_flex_flow(s_pause_ov, LV_FLEX_FLOW_COLUMN);
    lv_obj_add_flag(s_pause_ov, LV_OBJ_FLAG_HIDDEN);

    s_lbl_status = lv_label_create(s_pause_ov);
    lv_label_set_text(s_lbl_status, "Jogo pausado");
    lv_obj_set_style_text_font(s_lbl_status, &lv_font_montserrat_16, 0);
    lv_obj_set_style_text_color(s_lbl_status, lv_color_hex(0xFB923C), 0);

    auto add_pbtn = [&](const char *txt, uint32_t col, lv_event_cb_t cb) -> lv_obj_t * {
        lv_obj_t *b = lv_button_create(s_pause_ov);
        lv_obj_set_size(b, lv_pct(100), 36);
        lv_obj_set_style_radius(b, 10, 0);
        lv_obj_set_style_bg_color(b, lv_color_hex(col), 0);
        lv_obj_set_style_shadow_width(b, 0, 0);
        lv_obj_add_event_cb(b, cb, LV_EVENT_CLICKED, nullptr);
        lv_obj_t *l = lv_label_create(b);
        lv_label_set_text(l, txt);
        lv_obj_set_style_text_font(l, &lv_font_montserrat_14, 0);
        lv_obj_center(l);
        return l;
    };

    add_pbtn("Continuar", 0x059669, [](lv_event_t *) {
        s_resume_req.store(true);
    });

    s_lbl_vol = add_pbtn("Volume: 75%", 0x1E293B, [](lv_event_t *) {
        int v = (s_volume_pct.load() + 25) % 125;
        s_volume_pct.store(v);
        if (s_lbl_vol) lv_label_set_text_fmt(s_lbl_vol, "Volume: %d%%", v);
    });

    s_lbl_pause_ctrl = add_pbtn("Ctrl Ext: Parear", 0xC2410C, [](lv_event_t *) {
        emu_hal::ext_pad_start_pairing(15000);
        update_pause_ctrl_label();
        set_pause_status("Aguardando controle (15s)...");
    });

    add_pbtn("Salvar Estado", 0x0284C7, [](lv_event_t *) {
        std::string p = make_save_path(".sta");
        set_pause_status(SaveState(p.c_str()) == 0 ? "Estado salvo!" : "Falha ao salvar");
    });

    add_pbtn("Carregar Estado", 0x4F46E5, [](lv_event_t *) {
        std::string p = make_save_path(".sta");
        set_pause_status(LoadState(p.c_str()) == 0 ? "Estado carregado!" : "Sem estado salvo");
    });

    add_pbtn("Resetar Jogo", 0x475569, [](lv_event_t *) {
        s_reset_req.store(true);
        s_resume_req.store(true);
    });

    add_pbtn("Trocar ROM", 0x92400E, [](lv_event_t *) {
        s_exit_game.store(true);
    });

    add_pbtn("Voltar ao Factory OS", 0x991B1B, [](lv_event_t *) {
        s_exit_game.store(true);
        s_exit_factory.store(true);
    });

    lv_screen_load(s_scr_play);
    if (old) lv_obj_delete(old);
    emu_hal::display_unlock();
}

// ============================================================
// CICLO DE VIDA DA SESSAO DE JOGO
// ============================================================
void stop_game_session(void)
{
    s_running.store(false, std::memory_order_release);
    s_paused.store(false, std::memory_order_release);
    StopPCE();

    while (s_emu_task || s_audio_task || s_input_task) {
        vTaskDelay(pdMS_TO_TICKS(15));
    }

    emu_hal::display_pause_lvgl(false);
    emu_hal::audio_stop();

    if (s_pce_inited) {
        ShutdownPCE();
        s_pce_inited = false;
    }

    s_landscape.store(false, std::memory_order_relaxed);
    emu_hal::ext_pad_set_status("PCE", true);
}

bool start_game_session(const RomEntry &rom)
{
    s_cur_rom_base = rom.display_name;
    s_exit_game.store(false);
    s_menu_req.store(false);
    s_resume_req.store(false);
    s_reset_req.store(false);
    s_clear_screen_req.store(false);
    s_emu_is_paused.store(false);
    s_pad_state.store(0);
    s_src_w    = 256;
    s_src_h    = 224;
    s_cached_w = 0;
    s_cached_h = 0;

    // Aloca framebuffer do PCE em PSRAM (~95 KB+) para preservar SRAM interna
    if (!s_raw_vidbuf) {
        size_t vb_sz = static_cast<size_t>(XBUF_WIDTH * (XBUF_HEIGHT + 2) + 32);
        s_raw_vidbuf = static_cast<uint8_t *>(
            heap_caps_calloc(1, vb_sz, MALLOC_CAP_SPIRAM | MALLOC_CAP_8BIT));
        if (!s_raw_vidbuf) {
            s_raw_vidbuf = static_cast<uint8_t *>(
                heap_caps_calloc(1, vb_sz, MALLOC_CAP_INTERNAL | MALLOC_CAP_8BIT));
        }
        if (s_raw_vidbuf) {
            s_pce_vidbuf = s_raw_vidbuf + 16;
        }
    }
    for (int i = 0; i < 2; i++) {
        if (!s_dma_buf[i]) {
            s_dma_buf[i] = static_cast<uint16_t *>(
                heap_caps_calloc(kDstW * kSliceDstH, sizeof(uint16_t),
                                 MALLOC_CAP_DMA | MALLOC_CAP_INTERNAL));
        }
    }
    if (!s_pce_vidbuf || !s_dma_buf[0] || !s_dma_buf[1]) {
        ESP_LOGE(kTag, "Memoria insuficiente para buffers de video");
        return false;
    }

    memset(s_raw_vidbuf, 0, static_cast<size_t>(XBUF_WIDTH * (XBUF_HEIGHT + 2) + 32));
    build_pce_palette();

    if (InitPCE(kAudioRate, true) != 0) {
        ESP_LOGE(kTag, "InitPCE falhou");
        return false;
    }
    s_pce_inited = true;

    if (LoadFile(rom.full_path.c_str()) != 0) {
        ESP_LOGE(kTag, "LoadFile falhou: %s", rom.full_path.c_str());
        ShutdownPCE();
        s_pce_inited = false;
        return false;
    }

    emu_hal::audio_start(kAudioRate);
    emu_hal::audio_set_boost(300);

    build_play_screen();
    apply_orientation_surface(emu_hal::ext_pad_is_connected(), false);
    emu_hal::ext_pad_set_status("PCE", false);

    s_paused.store(false, std::memory_order_release);
    s_running.store(true, std::memory_order_release);

    BaseType_t ok_aud = xTaskCreatePinnedToCore(audio_task_fn,      "pce_audio", 4096, nullptr, 5, &s_audio_task, 0);
    BaseType_t ok_inp = xTaskCreatePinnedToCore(input_poll_task_fn, "pce_input", 3072, nullptr, 4, &s_input_task, 0);
    BaseType_t ok_emu = xTaskCreatePinnedToCore(emu_task_fn,        "pce_emu",   8192, nullptr, 5, &s_emu_task,   1);

    if (ok_aud != pdPASS || ok_inp != pdPASS || ok_emu != pdPASS) {
        ESP_LOGE(kTag, "Falha ao criar tasks (aud=%d inp=%d emu=%d, livre=%u B)",
                 (int)ok_aud, (int)ok_inp, (int)ok_emu,
                 (unsigned)heap_caps_get_free_size(MALLOC_CAP_INTERNAL));
        stop_game_session();
        return false;
    }

    ESP_LOGI(kTag, "PC Engine rodando: %s (land=%d, interno_livre=%u B)",
             rom.display_name.c_str(),
             s_landscape.load() ? 1 : 0,
             (unsigned)heap_caps_get_free_size(MALLOC_CAP_INTERNAL));
    return true;
}

} // namespace

// ============================================================
// CALLBACKS EXIGIDOS PELO PCE-GO (extern "C")
// ============================================================
extern "C" uint8_t *osd_gfx_framebuffer(int width, int height)
{
    if (width > 0 && height > 0) {
        s_src_w = width;
        s_src_h = height;
    }
    return s_draw_frame ? s_pce_vidbuf : nullptr;
}

extern "C" void osd_input_read(uint8_t joypads[8])
{
    wait_if_paused_core1();

    if (!s_running.load(std::memory_order_acquire)) {
        StopPCE();
        joypads[0] = 0;
        return;
    }

    joypads[0] = s_pad_state.load(std::memory_order_relaxed);
}

extern "C" void osd_vsync(void)
{
    wait_if_paused_core1();

    if (!s_running.load(std::memory_order_acquire)) {
        StopPCE();
        return;
    }

    if (s_clear_screen_req.exchange(false, std::memory_order_acq_rel)) {
        emu_hal::display_clear_black();
    }

    if (s_draw_frame) {
        pce_blit_frame();
    }

    constexpr int64_t kFrameUs = 16667; // 60 Hz
    s_next_frame_us += kFrameUs;
    int64_t now_us = esp_timer_get_time();
    int64_t rem_us = s_next_frame_us - now_us;

    if (rem_us > 1500) {
        vTaskDelay(pdMS_TO_TICKS(static_cast<uint32_t>(rem_us / 1000)));
        s_consecutive_skips = 0;
        s_yield_ctr = 0;
        s_draw_frame = true;
    } else if (rem_us < -kFrameUs && s_consecutive_skips < 3) {
        s_consecutive_skips++;
        s_draw_frame = false;
        if ((++s_yield_ctr & 7U) == 0) {
            vTaskDelay(1);
        }
    } else {
        if (rem_us < -kFrameUs * 4) s_next_frame_us = now_us;
        s_consecutive_skips = 0;
        s_draw_frame = true;
        if ((++s_yield_ctr & 7U) == 0) {
            vTaskDelay(1);
        }
    }
}

extern "C" void app_main(void)
{
    emu_hal::arm_factory_fallback_boot();

    ESP_LOGI(kTag, "Iniciando apt_pce...");
    if (!emu_hal::init()) {
        emu_hal::reboot_to_factory();
    }
    emu_hal::ext_pad_set_status("PCE", true);

    apt_splash::SplashScreen splash;
    if (emu_hal::display_lock(500)) {
        splash.show({
            .app_id          = "pce",
            .title           = "PC Engine",
            .subtitle        = "TurboGrafx-16",
            .fallback_symbol = LV_SYMBOL_PLAY,
            .accent_hex      = 0xF97316,
            .min_duration_ms = 1300,
        });
        emu_hal::display_unlock();
    }

    scan_roms();
    splash.waitRemaining();
    build_menu_screen();
    if (emu_hal::display_lock(300)) {
        splash.cleanup();
        emu_hal::display_unlock();
    }

    int ui_ticks = 0;

    while (true) {
        if (s_exit_factory.load() && !s_running.load()) {
            emu_hal::reboot_to_factory();
        }

        int launch = s_launch_idx.exchange(-1);
        if (launch >= 0 && launch < static_cast<int>(s_roms.size())) {
            if (!start_game_session(s_roms[launch])) {
                emu_hal::display_pause_lvgl(false);
                build_menu_screen();
            }
        }

        if (s_running.load()) {
            if (s_menu_req.exchange(false)) {
                if (s_paused.load()) resume_game_from_pause();
                else                 open_pause_menu();
            }

            if (s_resume_req.exchange(false)) {
                if (s_paused.load()) resume_game_from_pause();
            }

            // Alternancia automatica Retrato <-> Paisagem conforme conexao do controle externo
            if (!s_paused.load()) {
                bool want_land = emu_hal::ext_pad_is_connected();
                if (want_land != s_landscape.load(std::memory_order_relaxed)) {
                    ESP_LOGI(kTag, "Alternando orientacao -> land=%d", want_land ? 1 : 0);
                    pause_emu_sync();
                    apply_orientation_surface(want_land, true);
                    s_paused.store(false, std::memory_order_release);
                }
            }

            if (s_exit_game.exchange(false)) {
                stop_game_session();
                if (s_exit_factory.load()) {
                    emu_hal::reboot_to_factory();
                }
                scan_roms();
                build_menu_screen();
            }
        } else if ((++ui_ticks % 16) == 0) {
            if (emu_hal::display_lock(50)) {
                update_menu_ctrl_labels();
                emu_hal::display_unlock();
            }
            emu_hal::ext_pad_set_status("PCE", true);
        }

        vTaskDelay(pdMS_TO_TICKS(30));
    }
}
