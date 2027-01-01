fn main() {
    let target = std::env::var("TARGET").expect("Cargo provides TARGET");
    assert_eq!(
        target, "x86_64-unknown-linux-gnu",
        "the proved Snappy entries are for Linux GNU x86-64 only: declare the dependency under \
         [target.'cfg(all(target_arch = \"x86_64\", target_os = \"linux\", target_env = \"gnu\"))'.dependencies]"
    );
    let assemblies = [
        "asm/x86-64/generated/read-u24.s",
        "asm/x86-64/generated/write-u24.s",
        "asm/x86-64/generated/masked-crc32c.s",
        "asm/x86-64/generated/masked-crc32c-clmul.s",
        "asm/x86-64/generated/copy-crc32c-clmul.s",
        "asm/x86-64/generated/block-length.s",
        "asm/x86-64/generated/decompress-block.s",
        "asm/x86-64/generated/receive-step.s",
    ];
    for assembly in assemblies {
        println!("cargo:rerun-if-changed={assembly}");
    }
    cc::Build::new().files(assemblies).compile("nyx_snappy_v1");
}
