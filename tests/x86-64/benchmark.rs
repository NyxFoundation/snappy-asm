use std::hint::black_box;
use std::time::Instant;

unsafe extern "C" {
    fn nyx_snappy_v1_masked_crc32c(context: *mut u64) -> u64;
}

fn native(bytes: &[u8]) -> u32 {
    let mut context = [0u64; 32];
    context[10] = bytes.as_ptr() as u64;
    context[11] = bytes.len() as u64;
    assert_eq!(unsafe { nyx_snappy_v1_masked_crc32c(context.as_mut_ptr()) }, 0);
    context[11] as u32
}

fn measure(data: &[u8], call: fn(&[u8]) -> u32) -> Vec<f64> {
    let call = black_box(call);
    (0..7)
        .map(|_| {
            let start = Instant::now();
            for chunk in data.chunks(65_536) {
                black_box(call(black_box(chunk)));
            }
            start.elapsed().as_secs_f64()
        })
        .collect()
}

fn speed(bytes: usize, seconds: &[f64]) -> f64 {
    bytes as f64 / seconds.iter().copied().fold(f64::INFINITY, f64::min) / 1e6
}

fn main() {
    let mut seed = 0x534e_4150_5059_4352u64;
    let data: Vec<u8> = (0..10 * 1024 * 1024)
        .map(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed as u8
        })
        .collect();
    for length in 0..1025 {
        assert_eq!(native(&data[..length]), reference::software(&data[..length]));
    }
    for chunk in data.chunks(65_536) {
        assert_eq!(native(chunk), reference::software(chunk));
    }
    for round in 0..2 {
        let (ours, snap) = if round == 0 {
            (measure(&data, native), measure(&data, reference::software))
        } else {
            let snap = measure(&data, reference::software);
            (measure(&data, native), snap)
        };
        let native_mbps = speed(data.len(), &ours);
        let snap_mbps = speed(data.len(), &snap);
        let ratio = native_mbps / snap_mbps;
        println!(
            "{{\"round\":{round},\"native_mbps\":{native_mbps},\"snap_mbps\":{snap_mbps},\"ratio\":{ratio},\"native_seconds\":{ours:?},\"snap_seconds\":{snap:?}}}"
        );
    }
}
