#ifndef NYX_SNAPPY_H
#define NYX_SNAPPY_H

#include <stdint.h>

#if !defined(__x86_64__) || !defined(__linux__) || !defined(__ELF__)
#error "nyx-snappy requires x86-64 Linux ELF with the System V ABI"
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* All calls require a disjoint 256-byte context and valid buffers.
 * See docs/design/frame-primitives.md and block-decompression.md for contracts. */
typedef struct { uint64_t words[32]; } nyx_snappy_context;

/* in: [10] three-byte pointer; out: [10]=0, [11]=value, [12]=3; return 0 */
uint64_t nyx_snappy_v1_read_u24_le(nyx_snappy_context *ctx);
/* in: [10] value, [11] three-byte output pointer
 * out: success 0/3/0, overflow 1/0/0 without writes; return status */
uint64_t nyx_snappy_v1_write_u24_le(nyx_snappy_context *ctx);
/* in: [10] input pointer, [11] length; out: 0/masked-crc/length; return 0
 * A zero length allows a null input pointer. */
uint64_t nyx_snappy_v1_masked_crc32c(nyx_snappy_context *ctx);
/* The two entries below use PCLMULQDQ. Call them only after checking the CPU for it
 * (CPUID leaf 1, ECX bit 1). Without it they raise an invalid-opcode exception for
 * every input that is not empty. They use no table.
 * Both are slower than a CRC with SSE4.2 on short inputs: docs/design/crc-folding.md.
 *
 * Same contract as nyx_snappy_v1_masked_crc32c. */
uint64_t nyx_snappy_v1_masked_crc32c_clmul(nyx_snappy_context *ctx);
/* in: [10] input pointer, [11] length, [12] output pointer, disjoint from the input
 * out: 0/masked-crc/length, and the input copied to the output; return 0
 * The output needs exactly `length` bytes and may be uninitialized. */
uint64_t nyx_snappy_v1_copy_crc32c_clmul(nyx_snappy_context *ctx);

/* in: [10] input pointer, [11] compressed byte length
 * out: success 0/declared-u32-length/header-bytes; malformed 1/0/0.
 * Reads at most five bytes. Check the returned length before allocating. */
uint64_t nyx_snappy_v1_block_length(nyx_snappy_context *ctx);
/* in: [10] input pointer, [11] compressed byte length,
 *     [12] output pointer, [13] output capacity
 * out: [10] status (0 success, 1 malformed, 2 insufficient capacity),
 *      [11] completed output bytes, [12] input length on success, zero on error.
 * Input, output, and context must be disjoint. Null buffers require zero length.
 * Output bytes past the length declared by the block are never changed. On an error the
 * bytes before that length are unspecified after the completed ones: discard all output. */
uint64_t nyx_snappy_v1_decompress_block(nyx_snappy_context *ctx);

/* Receives one message, a u64 length and the Snappy frames that carry that many bytes, one
 * unit of input at a time. docs/design/receive-step.md has the contract.
 *
 * State, kept from call to call. Start with phase 0, the cap (below 2^63), need 1 and zeros.
 *   [0] phase, [1] cap, [2] declared length, [3] index of the length byte, [4] verified output,
 *   [5] frame bytes so far, [6] kind of the frame, [7] need
 * For each call: [8] input pointer, [9] its size, exactly the bytes needed,
 *   [10] output pointer, [11] output capacity, at least [4].
 * The rest is scratch space. The output is the same buffer, or a longer one that starts with the
 * verified bytes. Input, output and context must be disjoint.
 *
 * Returns
 *   0: the message is complete, and [4] is its length
 *   1: call again with the next [7] bytes of input
 *   2: call again with the same input once the output has room for [7] bytes in all
 *   3: refused; discard the state and the output
 * Output is written behind the verified bytes only and never read before it is written.
 *
 * Uses PCLMULQDQ for frames with data: check the CPU first, as above. */
typedef struct { uint64_t words[44]; } nyx_snappy_receive_context;
uint64_t nyx_snappy_v1_receive_step(nyx_snappy_receive_context *ctx);

#ifdef __cplusplus
}
static_assert(sizeof(nyx_snappy_context) == 256, "context size");
static_assert(alignof(nyx_snappy_context) == 8, "context alignment");
#else
_Static_assert(sizeof(nyx_snappy_context) == 256, "context size");
_Static_assert(_Alignof(nyx_snappy_context) == 8, "context alignment");
#endif
#endif
