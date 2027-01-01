/* Drives the receive step over streams from standard input, one "cap hex" a line, and prints what
 * became of each, as the Lean oracle does. The input of a call ends or starts at an inaccessible
 * page and is read-only; the output ends at one, has changing room, and starts anew when it grows. */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include "nyx_snappy.h"

extern uint64_t nyx_snappy_test_abi_stack(void *context, uint64_t (*entry)(nyx_snappy_receive_context *),
                                          uint64_t stack);

enum { PAGE = 4096, INPUT = 20 * PAGE, OUTPUT = 320 * PAGE, MAX_UNIT = 76490, FILL = 0xa5,
       STACK = 16 };
static uint64_t seed = 0x52454356;

static uint64_t next_random(void) {
    seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
    return seed;
}

static uint8_t *guarded(size_t size) {
    uint8_t *area = mmap(0, size + 2 * PAGE, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(area != MAP_FAILED && mprotect(area + PAGE, size, PROT_READ | PROT_WRITE) == 0);
    return area + PAGE;
}

static uint8_t *input_area, *output_area, *before, *verified;

static void move_output(uint8_t **output, size_t *room, size_t produced, size_t next) {
    memcpy(verified, *output, produced);
    memset(output_area, FILL, OUTPUT);
    assert(next <= OUTPUT);
    *room = next;
    *output = output_area + OUTPUT - next;
    memcpy(*output, verified, produced);
}

static size_t more_room(size_t need, size_t declared, size_t room) {
    const size_t some = next_random() % 100;
    switch (next_random() % 5) {
    case 0: return need - 1 > room ? need - 1 : need; /* still too little: the step asks again */
    case 1: return need + some;
    case 2: return declared;
    case 3: return declared + some;
    default: return need;
    }
}

/* The bytes a data frame says it holds: room is asked for these and only after the check of them. */
static uint64_t promised(uint64_t kind, const uint8_t *body, size_t size) {
    uint64_t value = 0;
    assert(size >= 4);
    if (kind == 1) return size - 4;
    for (size_t i = 0;; ++i) {
        assert(i < 5 && 4 + i < size && (i != 4 || body[8] < 16));
        value |= (uint64_t)(body[4 + i] & 127) << 7 * i;
        if (body[4 + i] < 128) return value;
    }
}

static void receive(uint64_t cap, const uint8_t *stream, size_t size) {
    nyx_snappy_receive_context context;
    uint64_t state[8] = {0, cap, 0, 0, 0, 0, 0, 1};
    uint8_t *output = output_area + OUTPUT;
    size_t at = 0, room = 0;
    memset(output_area, FILL, OUTPUT);
    for (;;) {
        const size_t need = state[7], produced = state[4];
        assert(need != 0 && need <= MAX_UNIT && produced <= room);
        if (size - at < need) {
            printf("waiting %zu", need - (size - at));
            for (size_t i = 0; i != produced; ++i) printf(" %u", output[i]);
            putchar('\n');
            return;
        }
        uint8_t *input = next_random() % 2 ? input_area : input_area + INPUT - need;
        assert(mprotect(input_area, INPUT, PROT_READ | PROT_WRITE) == 0);
        memcpy(input, stream + at, need);
        assert(mprotect(input_area, INPUT, PROT_READ) == 0);
        for (;;) {
            memset(&context, 0x77, sizeof context);
            memcpy(context.words, state, sizeof state);
            context.words[8] = (uintptr_t)input;
            context.words[9] = need;
            context.words[10] = (uintptr_t)output;
            context.words[11] = room;
            memcpy(before, output_area, OUTPUT);
            const uint64_t status = nyx_snappy_test_abi_stack(&context, nyx_snappy_v1_receive_step,
                                                              STACK);
            const uint8_t *old = before + (output - output_area);
            /* Verified bytes, and bytes past the end of the message, never change. */
            assert(memcmp(output, old, produced) == 0);
            if (state[0] != 0) {
                const size_t end = state[2] < room ? state[2] : room;
                assert(memcmp(output + end, old + end, room - end) == 0);
            } else assert(memcmp(output, old, room) == 0);
            if (status == 3) {
                puts("rejected");
                return;
            }
            if (status == 2) {
                assert(memcmp(output, old, room) == 0 && memcmp(context.words, state, 7 * 8) == 0);
                assert(context.words[7] > room && context.words[7] <= state[2] &&
                       context.words[7] <= produced + 65536);
                assert(state[0] == 2 && state[6] <= 1 &&
                       context.words[7] == produced + promised(state[6], input, need));
                move_output(&output, &room, produced, more_room(context.words[7], state[2], room));
                continue;
            }
            assert(status == 0 || status == 1);
            assert(context.words[4] >= produced && context.words[4] <= room && context.words[1] == cap);
            at += need;
            memcpy(state, context.words, sizeof state);
            if (status == 1) break;
            printf("done %zu", size - at);
            for (size_t i = 0; i != state[4]; ++i) printf(" %u", output[i]);
            putchar('\n');
            return;
        }
    }
}

int main(void) {
    assert(__builtin_cpu_supports("pclmul"));
    input_area = guarded(INPUT);
    output_area = guarded(OUTPUT);
    before = malloc(OUTPUT);
    verified = malloc(OUTPUT);
    char *line = 0;
    size_t space = 0;
    while (getline(&line, &space, stdin) > 0) {
        char *hex;
        const uint64_t cap = strtoull(line, &hex, 10);
        hex += strspn(hex, " ");
        const size_t size = strcspn(hex, "\n") / 2;
        uint8_t *stream = malloc(size + 1);
        for (size_t i = 0; i != size; ++i) {
            unsigned byte;
            assert(sscanf(hex + 2 * i, "%2x", &byte) == 1);
            stream[i] = (uint8_t)byte;
        }
        receive(cap, stream, size);
        free(stream);
    }
    return 0;
}
