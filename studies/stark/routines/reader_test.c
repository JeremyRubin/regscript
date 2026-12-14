// SPDX-License-Identifier: BSD-3-Clause
#include "reader.h"

#include <assert.h>
#include <stdio.h>

typedef struct {
    size_t budget;
    uint8_t bytes[32];
    unsigned iterations[32], used;
} Receipt;

static bool spend(void *user, size_t n)
{
    Receipt *receipt = user;
    if (n > receipt->budget) return false;
    receipt->budget -= n;
    return true;
}

static bool scan(void *user, RsSpan body)
{
    (void)user;
    return body.len == 1 && body.data[0] >= 1 && body.data[0] <= 3;
}

static bool call(void *user, RsSpan body, unsigned iteration, const RsSpan *args, unsigned arity,
                 RsSpan *results, unsigned result_count)
{
    Receipt *receipt = user;
    switch (body.data[0]) {
    case 1:
        if (arity != 1 || result_count != 1) return false;
        results[0] = args[0];
        return true;
    case 2:
        if (arity != 1 || result_count || args[0].len != 1 || receipt->used == 32) return false;
        receipt->iterations[receipt->used] = iteration;
        receipt->bytes[receipt->used++] = args[0].data[0];
        return true;
    case 3:
        if (arity || result_count != 1) return false;
        results[0] = (RsSpan){NULL, RS_VALUE_BYTES + 1};
        return true;
    default:
        return false;
    }
}

static RsRoutineStatus run(const uint8_t *data, size_t n, size_t capacity, Receipt *receipt)
{
    const RsRoutineHost host = {receipt, spend, scan, call};
    return rs_routines_run(&host, (RsSpan){data, n}, capacity);
}

static void scoped(void)
{
    const uint8_t code[] = {
        2, 1,1,1,1, 1,0,1,2,
        2,0,1,'A', 2,0,1,'B', // Two prefix results
        3,3, 3,0,1,'Z', 3,1,  // A literal leaves the previous distance unchanged
        0,2, 1,2,1, 3,3, 3,1,  // Select from the prefix, then use the selected result twice
    };
    Receipt receipt = {.budget = 1000};
    assert(run(code, sizeof(code), 15, &receipt) == RS_ROUTINE_OK);
    assert(receipt.used == 7 && !memcmp(receipt.bytes, "BZBAABB", 7));
    const unsigned ordinals[] = {256, 256, 256, 0, 0, 1, 1};
    assert(!memcmp(receipt.iterations, ordinals, sizeof(ordinals)));
    const size_t cost = 1000 - receipt.budget;
    receipt = (Receipt){.budget = cost};
    assert(run(code, sizeof(code), 15, &receipt) == RS_ROUTINE_OK && receipt.budget == 0);
    receipt = (Receipt){.budget = cost - 1};
    assert(run(code, sizeof(code), 15, &receipt) == RS_ROUTINE_INVALID);
    receipt = (Receipt){.budget = 1000};
    assert(run(code, sizeof(code), 14, &receipt) == RS_ROUTINE_INVALID);
}

static void rejects(const uint8_t *bytes, size_t size)
{
    Receipt receipt = {.budget = 1000};
    assert(run(bytes, size, 1024, &receipt) == RS_ROUTINE_INVALID);
}

#define REJECT(...) do { const uint8_t data[] = {__VA_ARGS__}; rejects(data, sizeof(data)); } while (0)

static void malformed(void)
{
    REJECT(0);
    REJECT(0x81,0);                           // Overlong ULEB
    REJECT(0xff,0xff,0xff,0xff,0x10);        // u32 overflow
    REJECT(1,15,1,1,1);                      // More registers than the native VM
    REJECT(1,0,0,0);
    REJECT(1,0,0,1,4);                       // An unused body still has to scan
    REJECT(1,1,1,1,1, 3);                    // Unknown routine
    REJECT(1,1,1,1,1, 2,0,2,0);             // Truncated literal
    REJECT(1,1,1,1,1, 2,3);                 // Empty result tape
    REJECT(1,1,1,1,1, 2,0,0, 2,2);          // Negative predicted distance
    REJECT(1,1,1,1,1, 2,0,0, 2,5);          // Distance beyond tape
    REJECT(1,1,1,1,1, 2,0,0, 1,1);          // SELECT outside loop
    REJECT(1,1,1,1,1, 2,0,0, 0,2, 1,1,2);  // Even the unselected candidate must exist
    REJECT(1,1,1,1,1, 0,0, 2,0,0);          // Zero loop visits
    REJECT(1,1,1,1,1, 0,0x81,2, 2,0,0);     // More than 256 visits
    REJECT(1,1,1,1,1, 0,1);
    REJECT(1,1,1,1,1, 0,1, 0,1, 2,0,0);     // Nested loop
    REJECT(1,0,1,1,3, 2);                    // Oversized callback result
}

int main(void)
{
    scoped();
    malformed();
    puts("Routine schedule, tape, metering and invalid encodings passed.");
}
