use std::hint::black_box;
use std::time::Instant;

unsafe extern "C" {
    fn nyx_snappy_v1_masked_crc32c(context: *mut u64) -> u64;
}

fn native(data: &[u8]) -> u32 {
    let mut context = [0u64; 32];
    context[10] = data.as_ptr() as u64;
    context[11] = data.len() as u64;
    // SAFETY: Fully initialized aligned context is disjoint from readable data.
    assert_eq!(
        unsafe { nyx_snappy_v1_masked_crc32c(context.as_mut_ptr()) },
        0
    );
    context[11] as u32
}

fn main() {
    for size in [0, 16, 80, 4096, 65536, 2 * 1024 * 1024] {
        let data: Vec<_> = (0..64)
            .map(|block| {
                (0..size)
                    .map(|i| ((i * 31 + block) % 251) as u8)
                    .collect::<Vec<_>>()
            })
            .collect();
        let functions = [native, reference::software, reference::automatic];
        let mut times = [Vec::new(), Vec::new(), Vec::new()];
        let calls = (262144 / size.max(1)).clamp(2, 8192);
        for bytes in &data {
            assert_eq!(native(bytes), reference::software(bytes));
            assert_eq!(native(bytes), reference::automatic(bytes));
        }
        for trial in 0..208 {
            for slot in 0..3 {
                let index = (slot + trial) % 3;
                let call = black_box(functions[index]);
                let start = Instant::now();
                for n in 0..calls {
                    black_box(call(black_box(&data[(trial * calls + n) % 64])));
                }
                if trial >= 8 {
                    times[index].push(start.elapsed().as_nanos() as f64 / calls as f64);
                }
            }
        }
        for (name, mut samples) in ["native", "snap-software", "snap-auto"]
            .into_iter()
            .zip(times)
        {
            let raw = samples.clone();
            samples.sort_by(f64::total_cmp);
            println!(
                "{{\"operation\":\"{name}\",\"size\":{size},\"sse42\":{},\"min_ns\":{},\"median_ns\":{},\"samples_ns\":{raw:?}}}",
                std::is_x86_feature_detected!("sse4.2"),
                samples[0],
                samples[100]
            );
        }
    }
}
