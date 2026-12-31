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

fn block(line: &str, out: &mut impl Write) {
    let mut numbers = line.split_whitespace();
    let capacity: usize = numbers.next().unwrap().parse().unwrap();
    // Upstream malformed regression files declare about 128 KiB.
    assert!(capacity <= 1_048_576);
    let input: Vec<u8> = numbers.map(|x| x.parse().unwrap()).collect();
    let length = snap::raw::decompress_len(&input);
    let mut output = vec![0xaa; capacity];
    let result = snap::raw::Decoder::new().decompress(&input, &mut output);
    write!(
        out,
        "{} {} {}",
        usize::from(length.is_ok()),
        length.unwrap_or(0),
        usize::from(result.is_ok())
    )
    .unwrap();
    if let Ok(size) = result {
        for byte in &output[..size] {
            write!(out, " {byte}").unwrap();
        }
    }
    writeln!(out).unwrap();
}

fn main() {
    let block_mode = std::env::args().nth(1).as_deref() == Some("--block");
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        if block_mode {
            block(&line, &mut out);
            continue;
        }
        let bytes: Vec<u8> = line
            .split_whitespace()
            .map(|token| token.parse().unwrap())
            .collect();
        writeln!(out, "{}", checksum(&bytes)).unwrap();
    }
}
