/* Browser scheduling tool. The verifier and its ABI stay independent. */
#include "z16.h"
#include <string.h>

enum { LIMIT = 4000000, PAGE = 2048, SLOTS = 64 };
static Z16Workspace work;
static uint8_t body[LIMIT], program[LIMIT], slots[PAGE * SLOTS];
static uint16_t expiry[(LIMIT + PAGE - 1) / PAGE];

uint8_t *schedule_body(void) { return body; }
uint8_t *schedule_program(void) { return program; }

const uint16_t *schedule_plan(size_t n, size_t size)
{
    if (n >= LIMIT || !z16_plan(&work, body, n, slots, size, expiry)) return NULL;
    return expiry;
}

static void compare_page(void *arg, size_t offset, const uint8_t *data, size_t length)
{
    if (memcmp(program + offset, data, length)) *(bool *)arg = false;
}

/* Check the replacement tape by decoding the complete candidate again. */
bool schedule_check(size_t n, size_t size)
{
    if (n >= LIMIT || size > LIMIT) return false;
    if (size <= sizeof(slots))
        return z16_decode(&work, body, n, slots, size) && !memcmp(program, slots, size);
    bool equal = true;
    return z16_decode_p2(&work, body, n, slots, size, compare_page, &equal) && equal;
}
