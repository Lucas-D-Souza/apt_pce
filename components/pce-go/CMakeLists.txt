file(GLOB pce_srcs "*.c")

idf_component_register(
    SRCS
        ${pce_srcs}
    INCLUDE_DIRS
        "."
    REQUIRES
        esp_rom
        esp_common
)

target_compile_options(${COMPONENT_LIB} PRIVATE
    -O3
    -Wno-sequence-point
    -Wno-unused
    -Wno-format
    -Wno-maybe-uninitialized
    -Wno-implicit-fallthrough
    -Wno-sign-compare
)