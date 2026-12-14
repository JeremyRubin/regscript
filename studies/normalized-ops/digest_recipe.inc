/* SPDX-License-Identifier: BSD-3-Clause */
/* A single SHA-256 preimage made of distinct, unmodified input registers
 * has the same length in any order. A zero mask means no digest so far. */
enum { RECIPE_UNKNOWN = 1u << RS_REGISTERS };
typedef struct { uint16_t written, inputs; } DigestRecipe;

static uint16_t register_bit(unsigned reg)
{
    return reg < RS_REGISTERS ? (uint16_t)(1u << reg) : 0;
}

/* Operands have already passed framing. The caller handles IF joins and
 * REPEAT separately. Only the digest work of routine bodies is summarized. */
static void recipe_step(DigestRecipe *recipe, unsigned op, unsigned dst,
                        unsigned kind, const uint8_t *operands, uint32_t hash_work)
{
    if (!recipe || recipe->inputs == RECIPE_UNKNOWN) return;
    if (op == OP_HASH && !recipe->inputs) {
        unsigned count = operands[1];
        uint16_t mask = 0;
        for (unsigned i = 0; i < count; ++i) {
            uint16_t bit = register_bit(operands[2 + i]);
            if (!bit || ((recipe->written | mask) & bit)) {
                recipe->inputs = RECIPE_UNKNOWN;
                return;
            }
            mask |= bit;
        }
        recipe->inputs = mask ? mask : RECIPE_UNKNOWN;
    } else if (hash_work) {
        recipe->inputs = RECIPE_UNKNOWN;
        return;
    }

    /* Mark even a read-only destination as clobbered. MUL has a second
     * destination. SIGSITE is forbidden anywhere in a routine body. */
    recipe->written |= register_bit(dst);
    if (op == OP_POLICY && kind == P_MUL)
        recipe->written |= register_bit(operands[0]);
}

static void recipe_join(DigestRecipe *yes, const DigestRecipe *no)
{
    yes->written |= no->written;
    if (yes->inputs != no->inputs) yes->inputs = RECIPE_UNKNOWN;
}

static uint32_t recipe_bound(uint16_t inputs, const Lengths *args, unsigned arity,
                             uint32_t fallback)
{
    if (!inputs || inputs == RECIPE_UNKNOWN) return fallback;
    unsigned bytes = 0;
    for (unsigned reg = 0; inputs; ++reg, inputs >>= 1) {
        if (inputs & 1u) bytes += reg < arity ? args->reg[reg] : RS_VALUE_BYTES;
    }
    uint32_t bound = padded_blocks(bytes);
    return bound < fallback ? bound : fallback;
}
