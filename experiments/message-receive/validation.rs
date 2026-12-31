//! Differential controls for complete messages, truncation, CRC and exact stop.
use verity_p2p::beacon::Protocol;

fn wire(data: &[u8]) -> Vec<u8> {
    let mut bytes = vec![0; 5];
    verity_p2p::wire::varint::write_varint(&mut bytes, data.len() as u64);
    bytes.extend(verity_p2p::wire::snappy::compress_framed(data).unwrap());
    bytes
}

fn rejected(bytes: &[u8], fragment: usize) {
    let reference = super::reference(bytes, Protocol::BlocksByRange, fragment);
    for hardware in [false, true] {
        let native = super::adapter::receive(bytes, Protocol::BlocksByRange, fragment, hardware);
        if let Ok((value, consumed)) = &native {
            if *consumed < bytes.len() {
                assert_eq!(super::reference(&bytes[..*consumed], Protocol::BlocksByRange, fragment).unwrap(), *value);
                continue;
            }
        }
        match (&reference, &native) {
            (Ok(a), Ok((b, consumed))) => { assert_eq!(a, b); assert_eq!(*consumed, bytes.len()); }
            (Err(_), Err(_)) => {}
            // End of an empty stream is a zero-chunk response, not one message.
            (Ok(_), Err(_)) if bytes.is_empty() => {}
            _ => panic!("malformed-message disagreement at {} bytes: reference={}, native={}", bytes.len(), reference.is_ok(), native.is_ok()),
        }
    }
}

pub fn run() {
    assert!(std::is_x86_feature_detected!("sse4.2"));
    let mut state = 0x9368c753a1u64;
    for size in [0, 1, 92, 4096, 65536, 65537, 200_000] {
        for random in [false, true] {
            let data: Vec<_> = (0..size).map(|_| {
                state ^= state << 13; state ^= state >> 7; state ^= state << 17;
                if random { state as u8 } else { 0 }
            }).collect();
            let bytes = wire(&data);
            for fragment in [1, 4096, usize::MAX] {
                for hardware in [false, true] {
                    super::validate(&bytes, Protocol::BlocksByRange, fragment, hardware);
                }
                for cut in (0..bytes.len().min(32)).chain(bytes.len().saturating_sub(8)..bytes.len()) {
                    rejected(&bytes[..cut], fragment);
                }
            }
            for _ in 0..80 {
                state ^= state << 13; state ^= state >> 7; state ^= state << 17;
                let mut bad = bytes.clone();
                let index = 5 + state as usize % (bad.len() - 5);
                bad[index] ^= 1 << ((state >> 32) % 8);
                rejected(&bad, 4096);
            }
        }
    }
    let mut over = vec![0; 5];
    verity_p2p::wire::varint::write_varint(&mut over, 10 * 1024 * 1024 + 1);
    rejected(&over, 4096);
    eprintln!("Complete-message differential, 1-byte fragments, truncation, mutation, over-cap and next-message controls passed");
}
