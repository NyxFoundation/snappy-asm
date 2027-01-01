//! The complete unsafe boundary; no pointer escapes a call.

use std::mem::MaybeUninit;

use crate::{Clmul, NativeResult};

#[repr(C)]
struct Context {
    words: [u64; 32],
}

const _: () = assert!(size_of::<Context>() == 256 && align_of::<Context>() == 8);

unsafe extern "C" {
    fn nyx_snappy_v1_read_u24_le(context: *mut Context) -> u64;
    fn nyx_snappy_v1_masked_crc32c(context: *mut Context) -> u64;
    fn nyx_snappy_v1_masked_crc32c_clmul(context: *mut Context) -> u64;
    fn nyx_snappy_v1_copy_crc32c_clmul(context: *mut Context) -> u64;
    fn nyx_snappy_v1_block_length(context: *mut Context) -> u64;
    fn nyx_snappy_v1_decompress_block(context: *mut Context) -> u64;
    #[cfg(not(all(test, miri)))]
    fn nyx_snappy_v1_receive_step(context: *mut ReceiveContext) -> u64;
}

// Miri cannot run assembly. A model with the same contract takes its place there.
#[cfg(all(test, miri))]
use crate::receive::model::step as nyx_snappy_v1_receive_step;

fn input_call(bytes: &[u8], entry: unsafe extern "C" fn(*mut Context) -> u64) -> NativeResult {
    let mut context = Context { words: [0; 32] };
    context.words[10] = bytes.as_ptr() as u64;
    context.words[11] = bytes.len() as u64;
    // SAFETY: All callers select a read-only leaf for this readable slice. The
    // fixed u24 caller supplies exactly three bytes. The local aligned context
    // and live return address are disjoint from the input. No pointer is retained.
    // The table entry's private read-only table is disjoint from Rust allocations and stacks;
    // its exact bytes and RIP-relative link address are checked by producer and
    // consumer CI. The leaves preserve input, caller memory and SysV state.
    let status = unsafe { entry(&mut context) };
    NativeResult {
        status,
        words: [context.words[10], context.words[11], context.words[12]],
    }
}

pub(super) fn read_u24(bytes: &[u8; 3]) -> NativeResult {
    input_call(bytes, nyx_snappy_v1_read_u24_le)
}

pub(super) fn crc(bytes: &[u8]) -> NativeResult {
    input_call(bytes, nyx_snappy_v1_masked_crc32c)
}

/// The token says the CPU has PCLMULQDQ, which `input_call` does not know about.
pub(super) fn crc_clmul(_cpu: Clmul, bytes: &[u8]) -> NativeResult {
    input_call(bytes, nyx_snappy_v1_masked_crc32c_clmul)
}

/// `output` must be as long as `bytes`; a zero status means all of it has been written.
pub(super) fn copy_crc_clmul(
    _cpu: Clmul,
    bytes: &[u8],
    output: &mut [MaybeUninit<u8>],
) -> NativeResult {
    assert_eq!(bytes.len(), output.len());
    let mut context = Context { words: [0; 32] };
    context.words[10] = bytes.as_ptr() as u64;
    context.words[11] = bytes.len() as u64;
    context.words[12] = output.as_mut_ptr() as u64;
    // SAFETY: The token proves the CPU has the instruction set. The shared input and
    // the exclusive output are valid, disjoint and equally long. The proved leaf
    // writes every output byte without reading one first, changes only the three
    // result words besides, preserves SysV state and retains no pointer.
    let status = unsafe { nyx_snappy_v1_copy_crc32c_clmul(&mut context) };
    NativeResult {
        status,
        words: [context.words[10], context.words[11], context.words[12]],
    }
}

pub(super) fn length(bytes: &[u8]) -> NativeResult {
    input_call(bytes, nyx_snappy_v1_block_length)
}

pub(super) fn decode(bytes: &[u8], output: &mut [u8]) -> NativeResult {
    let mut context = Context { words: [0; 32] };
    context.words[10] = bytes.as_ptr() as u64;
    context.words[11] = bytes.len() as u64;
    context.words[12] = output.as_mut_ptr() as u64;
    context.words[13] = output.len() as u64;
    // SAFETY: Rust's shared input and exclusive initialized output establish
    // valid nonwrapping, disjoint spans, also disjoint from this local context
    // and the return address. Empty spans need no readable/writable byte. The
    // proved leaf writes only output bytes and result words, preserves all
    // other owned/caller memory and SysV state, and retains no pointer.
    let status = unsafe { nyx_snappy_v1_decompress_block(&mut context) };
    NativeResult {
        status,
        words: [context.words[10], context.words[11], context.words[12]],
    }
}

/// The context of the receive step: what it keeps from call to call, what it is given for
/// one call, and its scratch space.
#[repr(C)]
pub(crate) struct ReceiveContext {
    pub(crate) state: [u64; 8],
    pub(crate) input: *const u8,
    pub(crate) input_length: u64,
    pub(crate) output: *mut u8,
    pub(crate) capacity: u64,
    scratch: [u64; 32],
}

const _: () = assert!(size_of::<ReceiveContext>() == 352 && align_of::<ReceiveContext>() == 8);

/// What the step answered. `Broken` is an answer the proof excludes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Reply {
    /// The message is complete.
    Done,
    /// The next unit is needed.
    Input,
    /// The output must hold this many bytes in all; then the same input again.
    Room(usize),
    Rejected,
    Broken,
}

/// The numbers a message keeps between two steps: phase, cap, declared length, index of the
/// length byte, verified output, frame bytes so far, kind of the frame, and the next unit.
pub(super) struct ReceiveState([u64; 8]);

impl ReceiveState {
    pub(super) fn new(cap: usize) -> Self {
        // The contract asks for a cap below 2^63. No `Vec` is longer than `isize::MAX`.
        let cap = cap.min(isize::MAX as usize);
        Self([0, cap as u64, 0, 0, 0, 0, 0, 1])
    }

    /// The size of the next unit. 0 once the message is complete or refused: no step follows.
    pub(super) fn need(&self) -> usize {
        self.0[7] as usize
    }

    /// The length of the message, once all of it has been read.
    pub(super) fn length(&self) -> Option<usize> {
        (self.0[0] != 0).then_some(self.0[2] as usize)
    }

    /// The bytes of all frames whose headers have been accepted, headers included.
    pub(super) fn frames(&self) -> u64 {
        self.0[5]
    }

    /// One step. `input` must be the `need()` bytes asked for, and `output` the one that all
    /// earlier steps of this message were given; its length is the verified size.
    pub(super) fn step(&mut self, _cpu: Clmul, input: &[u8], output: &mut Vec<u8>) -> Reply {
        let need = self.need();
        assert!(need != 0 && input.len() == need && output.len() as u64 == self.0[4]);
        let mut context = ReceiveContext {
            state: self.0,
            input: input.as_ptr(),
            input_length: input.len() as u64,
            output: output.as_mut_ptr(),
            capacity: output.capacity() as u64,
            scratch: [0; 32],
        };
        // The state is spent unless the step says that the message goes on.
        self.0[7] = 0;
        // SAFETY: The token proves the CPU has PCLMULQDQ. The state is a valid one: it is the
        // initial one or what an accepted step left, and a cap is below 2^63. The shared input
        // is as long as the state asks for, and the exclusive allocation of `output` has the
        // given capacity; both are disjoint from this local context and from the stack below
        // it, of which the step uses 16 bytes. The proved step owns nothing else but its
        // table. Its reply does not depend on what the output holds behind the verified
        // bytes, which may be uninitialized; the verified ones and the input do not change.
        // It preserves SysV state and retains no pointer.
        let status = unsafe { nyx_snappy_v1_receive_step(&mut context) };
        match status {
            0 | 1 => {
                let verified = context.state[4] as usize;
                if verified < output.len() || verified > output.capacity() {
                    return Reply::Broken;
                }
                self.0 = context.state;
                // SAFETY: `verified` is within the allocation, and the contract says that the
                // new bytes follow the verified ones up to it. What a step has written beyond
                // it stays out of the length, so neither an error nor a later step exposes it.
                unsafe { output.set_len(verified) };
                if status == 0 {
                    self.0[7] = 0;
                    Reply::Done
                } else {
                    Reply::Input
                }
            }
            2 => {
                self.0[7] = need as u64;
                Reply::Room(context.state[7] as usize)
            }
            3 => Reply::Rejected,
            _ => Reply::Broken,
        }
    }
}
