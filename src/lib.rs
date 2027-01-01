//! Bounded Snappy receive primitives and framing, independent of the network stack.
//!
//! All native entries come from the pinned, proved snappy-asm producer. Rust
//! owns allocation, asynchronous I/O, frame accounting and result validation.
//! Errors never expose partially decoded output. Compression is not provided.

use std::{io, mem::MaybeUninit};

#[allow(unsafe_code)]
mod ffi;
mod frame;
mod receive;
mod validate;

pub use frame::{FrameLimits, read_framed};
pub use receive::Incoming;

#[derive(Clone, Copy)]
struct NativeResult {
    status: u64,
    words: [u64; 3],
}

fn malformed(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

fn allocate(length: usize) -> io::Result<Vec<u8>> {
    let mut output = Vec::new();
    output.try_reserve_exact(length).map_err(|_| {
        io::Error::new(
            io::ErrorKind::OutOfMemory,
            "Snappy output allocation failed",
        )
    })?;
    output.resize(length, 0);
    Ok(output)
}

/// Reads exactly three little-endian length bytes using the proved primitive.
pub fn read_u24_le(bytes: &[u8; 3]) -> io::Result<usize> {
    validate::scalar(ffi::read_u24(bytes), 3, 0xff_ffff).map(|value| value as usize)
}

/// Computes Snappy's masked CRC-32C, including for empty input.
pub fn masked_crc32c(bytes: &[u8]) -> io::Result<u32> {
    validate::scalar(ffi::crc(bytes), bytes.len(), u32::MAX.into()).map(|value| value as u32)
}

/// Proof that this CPU has PCLMULQDQ, which the folding checksums need.
///
/// Get it once and keep it: it is `Copy`, and no other value lets them be called. Without
/// it use [`masked_crc32c`], or another implementation.
///
/// The folding checksums use no table. They pay off on long inputs. Where a checksum with the
/// SSE4.2 instruction stops being faster depends on `length % 128`: on a Ryzen 9 PRO 8945HS at
/// 512 bytes, but only after 1,151 for a remainder of 127. `docs/design/crc-folding.md` has
/// the measurements by length.
#[derive(Clone, Copy, Debug)]
pub struct Clmul(());

impl Clmul {
    /// Checks the CPU. The standard library reads CPUID once and remembers the answer.
    #[must_use]
    pub fn detect() -> Option<Self> {
        std::is_x86_feature_detected!("pclmulqdq").then_some(Self(()))
    }

    /// Computes the same checksum as [`masked_crc32c`] by carry-less multiplication.
    pub fn masked_crc32c(self, bytes: &[u8]) -> io::Result<u32> {
        validate::scalar(ffi::crc_clmul(self, bytes), bytes.len(), u32::MAX.into())
            .map(|value| value as u32)
    }

    /// Copies `bytes` to `output` and returns their checksum with the written output.
    ///
    /// The output may be uninitialized. Rejects an output of another length.
    #[allow(unsafe_code)]
    pub fn copy_crc32c<'a>(
        self,
        bytes: &[u8],
        output: &'a mut [MaybeUninit<u8>],
    ) -> io::Result<(u32, &'a mut [u8])> {
        if bytes.len() != output.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "Snappy copy needs an output as long as its input",
            ));
        }
        let result = ffi::copy_crc_clmul(self, bytes, output);
        let crc = validate::scalar(result, bytes.len(), u32::MAX.into())? as u32;
        // SAFETY: `validate::scalar` accepted a zero status, for which the proved
        // contract says that every output byte has been written.
        let written = unsafe { &mut *(std::ptr::from_mut(output) as *mut [u8]) };
        Ok((crc, written))
    }
}

/// Queries the raw u32 decoded length before allocating; rejects empty input.
pub fn block_length(bytes: &[u8]) -> io::Result<usize> {
    validate::length(ffi::length(bytes), bytes.len())
}

/// Decodes one complete raw block, checking its declared length before allocation.
///
/// Rejects trailing input and invalid tags. No output is returned on any error.
pub fn decompress_block(bytes: &[u8], max: usize) -> io::Result<Vec<u8>> {
    let length = block_length(bytes)?;
    if length > max {
        return Err(malformed("Snappy block exceeds the payload cap"));
    }
    let mut output = allocate(length)?;
    decompress_into(bytes, &mut output)?;
    Ok(output)
}

// Private: public APIs must discard every error output, even completed tags.
fn decompress_into(bytes: &[u8], output: &mut [u8]) -> io::Result<()> {
    validate::decoded(ffi::decode(bytes, output), bytes.len(), output.len())
}

#[cfg(test)]
mod tests;
