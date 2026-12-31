use std::path::Path;

type Corpus = Vec<(String, Vec<Vec<u8>>)>;

fn random(seed: &mut u64) -> u8 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed as u8
}

// Vary the complete block sequence, not only a prefix of a repeated block.
fn windows(bytes: &[u8], length: usize) -> Vec<Vec<u8>> {
    let count = 64;
    (0..count)
        .map(|i| {
            let start = i * (bytes.len() - length) / (count - 1);
            bytes[start..start + length].to_vec()
        })
        .collect()
}

// Synthetic SSZ-shaped inputs, not consensus vectors or captured messages.
// Roots/signatures are independent opaque bytes; slot/index/offset fields and
// padding resemble containers and lists. No cryptographic operations occur.
fn ssz(seed: &mut u64, length: usize, signature_stride: usize) -> Vec<u8> {
    (0..length)
        .map(|i| {
            let position = i % signature_stride;
            let noise = random(seed);
            match position {
                0..=7 => {
                    if position < 3 {
                        noise
                    } else {
                        0
                    }
                }
                8..=39 => noise,   // root
                40..=135 => noise, // 96-byte signature
                _ => {
                    if position % 8 < 2 {
                        noise % 16
                    } else {
                        0
                    }
                }
            }
        })
        .collect()
}

pub fn corpus(directory: &Path) -> Corpus {
    let mut corpus = Vec::new();
    for name in [
        "alice29.txt",
        "asyoulik.txt",
        "lcet10.txt",
        "plrabn12.txt",
        "urls.10K",
        "kppkn.gtb",
        "html_x_4",
        "geo.protodata",
        "paper-100k.pdf",
        "fireworks.jpeg",
        "html",
    ] {
        let bytes = std::fs::read(directory.join(name)).unwrap();
        for length in [4096, 65536] {
            corpus.push((format!("google-{name}-{length}"), windows(&bytes, length)));
        }
    }
    let mut seed = 0x534e_4150_5059u64;
    for (name, length, stride) in [
        ("ssz-signed-block", 65536, 256),
        ("ssz-vote", 256, 144),
        ("ssz-column-46k", 46 * 1024, 160),
    ] {
        let blocks = (0..64).map(|_| ssz(&mut seed, length, stride)).collect();
        corpus.push((name.into(), blocks));
    }
    for length in [16, 100, 1024, 4096, 65536] {
        let blocks = (0..64)
            .map(|_| (0..length).map(|_| random(&mut seed)).collect())
            .collect();
        corpus.push((format!("incompressible-{length}"), blocks));
    }
    for period in [1, 3, 7, 16] {
        let blocks = (0..64)
            .map(|block| {
                let mut pattern: Vec<_> = (0..period).map(|_| random(&mut seed)).collect();
                pattern[0] = block as u8;
                (0..65536).map(|i| pattern[i % period]).collect()
            })
            .collect();
        corpus.push((format!("repeat-{period}"), blocks));
    }
    corpus
}
