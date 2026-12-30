use std::io::{self, BufRead, Write};

fn checksum(bytes: &[u8]) -> u32 {
    assert!(!bytes.is_empty() && bytes.len() <= 65_536);
    let mut encoder = snap::write::FrameEncoder::new(Vec::new());
    encoder.write_all(bytes).unwrap();
    let frame = encoder.into_inner().unwrap();
    assert_eq!(&frame[..10], b"\xff\x06\x00\x00sNaPpY");
    assert!(frame[10] <= 1);
    u32::from_le_bytes(frame[14..18].try_into().unwrap())
}

fn main() {
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    for line in io::stdin().lock().lines() {
        let bytes: Vec<u8> = line
            .unwrap()
            .split_whitespace()
            .map(|token| token.parse().unwrap())
            .collect();
        writeln!(out, "{}", checksum(&bytes)).unwrap();
    }
}
