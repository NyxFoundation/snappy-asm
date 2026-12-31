use super::{CANDIDATES, call};

fn random(seed: &mut u64) -> u8 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed as u8
}

fn declared(input: &[u8]) -> Option<usize> {
    let mut value = 0usize;
    for index in 0..5 {
        let byte = *input.get(index)?;
        if index == 4 && byte > 15 {
            return None;
        }
        value |= usize::from(byte & 127) << (index * 7);
        if byte < 128 {
            return Some(value);
        }
    }
    None
}

fn check(input: &[u8], capacity: usize) {
    let mut reference = vec![0xa5; capacity];
    let expected = call(CANDIDATES[0].1, input, &mut reference);
    for (name, decoder) in &CANDIDATES[1..] {
        let mut output = vec![0xa5; capacity];
        let actual = call(*decoder, input, &mut output);
        assert_eq!(actual, expected, "{name}: input {input:?}");
        let completed = actual[1] as usize;
        assert_eq!(
            output[..completed],
            reference[..completed],
            "{name}: completed prefix"
        );
        let unchanged = if *name == "strict" {
            completed
        } else {
            declared(input).unwrap_or(0).min(capacity)
        };
        assert!(
            output[unchanged..].iter().all(|b| *b == 0xa5),
            "{name}: output frame"
        );
        if actual[0] == 0 {
            assert_eq!(output, reference);
        }
    }
}

fn prefix(mut value: usize) -> Vec<u8> {
    let mut bytes = Vec::new();
    while value >= 128 {
        bytes.push((value as u8 & 127) | 128);
        value >>= 7;
    }
    bytes.push(value as u8);
    bytes
}

fn copies() {
    for offset in 1..=64 {
        for length in 1..=64 {
            for kind in [2, 3] {
                let mut input = prefix(offset + length);
                if offset <= 60 {
                    input.push(((offset - 1) << 2) as u8);
                } else {
                    input.extend([240, (offset - 1) as u8]);
                }
                input.extend((0..offset).map(|i| (i * 7 + 1) as u8));
                input.push((((length - 1) << 2) | kind) as u8);
                input.extend((offset as u32).to_le_bytes().iter().take(if kind == 2 {
                    2
                } else {
                    4
                }));
                for cap in [
                    0,
                    offset + length - 1,
                    offset + length,
                    offset + length + 17,
                ] {
                    check(&input, cap);
                }
            }
        }
    }
}

pub fn run() {
    copies();
    let mut seed = 0x534e_4150_5059u64;
    for case in 0..4000 {
        let length = case % 1024;
        let period = 1 + case % 31;
        let pattern: Vec<_> = (0..period).map(|_| random(&mut seed)).collect();
        let data: Vec<_> = (0..length)
            .map(|i| {
                if case % 2 == 0 {
                    pattern[i % period]
                } else {
                    random(&mut seed)
                }
            })
            .collect();
        let encoded = snap::raw::Encoder::new().compress_vec(&data).unwrap();
        check(&encoded, length + 16);
        for _ in 0..12 {
            let mut bad = encoded.clone();
            let index = usize::from(random(&mut seed)) % bad.len();
            bad[index] ^= random(&mut seed);
            check(&bad, length + 16);
        }
        check(&encoded[..encoded.len() / 2], length + 16);
    }
    for length in 0..64 {
        for _ in 0..256 {
            let input: Vec<_> = (0..length).map(|_| random(&mut seed)).collect();
            check(&input, 4096);
        }
    }
    eprintln!(
        "prototype/reference differential: copy offsets, capacities, 48k mutations and random malformed inputs pass"
    );
}
