use std::hint::black_box;
use std::time::Instant;

unsafe extern "C" {
    fn nyx_snappy_v1_masked_crc32c(context: *mut u64) -> u64;
    fn prototype_crc_8(input: *const u8, size: usize) -> u32;
    fn prototype_crc_16(input: *const u8, size: usize) -> u32;
    fn prototype_crc_32(input: *const u8, size: usize) -> u32;
    fn prototype_crc_hardware(input: *const u8, size: usize) -> u32;
    fn prototype_crc_parallel(input: *const u8, size: usize) -> u32;
    fn prototype_clmul_4_table(out: *mut u8, input: *const u8, size: usize) -> u32;
    fn prototype_clmul_4_barrett(out: *mut u8, input: *const u8, size: usize) -> u32;
    fn prototype_clmul_6_table(out: *mut u8, input: *const u8, size: usize) -> u32;
    fn prototype_clmul_8_table(out: *mut u8, input: *const u8, size: usize) -> u32;
    fn prototype_clmul_8_barrett(out: *mut u8, input: *const u8, size: usize) -> u32;
    fn prototype_vpclmul(out: *mut u8, input: *const u8, size: usize) -> u32;
}

fn proved(data: &[u8]) -> u32 {
    let mut context = [0u64; 32];
    context[10] = data.as_ptr() as u64;
    context[11] = data.len() as u64;
    assert_eq!(
        unsafe { nyx_snappy_v1_masked_crc32c(context.as_mut_ptr()) },
        0
    );
    context[11] as u32
}

fn functions() -> Vec<(&'static str, fn(&[u8]) -> u32)> {
    let mut list: Vec<(&str, fn(&[u8]) -> u32)> = vec![
        ("proved", proved),
        ("snap-software", reference::software),
        ("snap-auto", reference::automatic),
        ("slice8", |b| unsafe {
            prototype_crc_8(b.as_ptr(), b.len())
        }),
        ("slice16", |b| unsafe {
            prototype_crc_16(b.as_ptr(), b.len())
        }),
        ("slice32", |b| unsafe {
            prototype_crc_32(b.as_ptr(), b.len())
        }),
    ];
    if std::is_x86_feature_detected!("sse4.2") {
        list.push(("hardware", |b| unsafe {
            prototype_crc_hardware(b.as_ptr(), b.len())
        }));
        list.push(("parallel", |b| unsafe {
            prototype_crc_parallel(b.as_ptr(), b.len())
        }));
    }
    if std::is_x86_feature_detected!("pclmulqdq") {
        let folded: [(&str, fn(&[u8]) -> u32); 5] = [
            ("clmul4", |b| unsafe { prototype_clmul_4_table(std::ptr::null_mut(), b.as_ptr(), b.len()) }),
            ("clmul4-barrett", |b| unsafe { prototype_clmul_4_barrett(std::ptr::null_mut(), b.as_ptr(), b.len()) }),
            ("clmul6", |b| unsafe { prototype_clmul_6_table(std::ptr::null_mut(), b.as_ptr(), b.len()) }),
            ("clmul8", |b| unsafe { prototype_clmul_8_table(std::ptr::null_mut(), b.as_ptr(), b.len()) }),
            ("clmul8-barrett", |b| unsafe { prototype_clmul_8_barrett(std::ptr::null_mut(), b.as_ptr(), b.len()) }),
        ];
        list.extend(folded);
    }
    if std::is_x86_feature_detected!("vpclmulqdq") && std::is_x86_feature_detected!("avx2") {
        list.push(("vpclmul256-reference", |b| unsafe {
            prototype_vpclmul(std::ptr::null_mut(), b.as_ptr(), b.len())
        }));
    }
    list
}

fn validate(functions: &[(&str, fn(&[u8]) -> u32)]) {
    let mut seed = 0x1234abcd6789u64;
    let data: Vec<_> = (0..70000)
        .map(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed as u8
        })
        .collect();
    for offset in 0..16 {
        for size in (0..1024).chain([4095, 4096, 65535, 65536]) {
            let input = &data[offset..offset + size];
            let expected = reference::software(input);
            for (name, call) in functions {
                assert_eq!(call(input), expected, "{name} size={size} offset={offset}");
            }
        }
    }
    eprintln!("CRC probes match snap on all tested tails, alignments and multi-lane boundaries");
}

fn main() {
    let functions = functions();
    validate(&functions);
    for size in [0usize, 1, 8, 15, 16, 24, 63, 80, 92, 128, 256, 512, 1024, 4096, 16384, 65536, 2 * 1024 * 1024] {
        let data: Vec<_> = (0..64)
            .map(|block| {
                (0..size)
                    .map(|i| ((i * 31 + block) % 251) as u8)
                    .collect::<Vec<_>>()
            })
            .collect();
        let mut times = vec![Vec::new(); functions.len()];
        let calls = (262144 / size.max(1)).clamp(2, 8192);
        let trials = std::env::var("TRIALS").map_or(160, |x| x.parse::<usize>().unwrap());
        for trial in 0..trials + 12 {
            for slot in 0..functions.len() {
                let index = (slot + trial) % functions.len();
                let call = black_box(functions[index].1);
                let start = Instant::now();
                for n in 0..calls {
                    black_box(call(black_box(&data[(trial * calls + n) % 64])));
                }
                if trial >= 12 {
                    times[index].push(start.elapsed().as_nanos() as f64 / calls as f64);
                }
            }
        }
        for ((name, _), samples) in functions.iter().zip(times) {
            println!("{{\"candidate\":\"{name}\",\"size\":{size},\"samples_ns\":{samples:?}}}");
        }
    }
}
