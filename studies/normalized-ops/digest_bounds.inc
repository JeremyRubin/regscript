/* SPDX-License-Identifier: BSD-3-Clause */
/* Successful writes cannot exceed these ceilings. Unknown loop and routine
 * inputs use the VM limit. A register facts table contains no witness data. */
typedef struct {
    uint16_t reg[RS_REGISTERS];
    uint16_t read, assigned; /* Inputs consulted before a definite write in this region. */
} Lengths;

typedef struct { Lengths wide, local; } RegisterBounds;

static void unknown_lengths(Lengths *lengths)
{
    for (unsigned i = 0; i < RS_REGISTERS; ++i) lengths->reg[i] = RS_VALUE_BYTES;
}

static unsigned bank_width(const Deques *banks, unsigned id)
{
    return id < banks->count ? banks->banks[id].width : RS_VALUE_BYTES;
}

static unsigned source_length(Lengths *lengths, const Deques *banks, unsigned selector)
{
    if (selector < RS_REGISTERS) {
        lengths->read |= (1u << selector) & ~lengths->assigned;
        return lengths->reg[selector];
    }
    if ((selector >= 0x10 && selector < 0x20) || selector == 0x30) return 1;
    if (selector >= 0x20 && selector < 0x30) return selector - 0x20;
    if (selector >= 0x40 && selector < 0x80) return bank_width(banks, (selector - 0x40) >> 3);
    return RS_VALUE_BYTES;
}

/* A vector is structurally complete before this function inspects it. */
static unsigned vector_length(Lengths *lengths, const Deques *banks, const uint8_t *vector)
{
    unsigned total = 0;
    for (unsigned i = 1; i <= vector[0]; ++i) {
        unsigned s = vector[i];
        total += s >= 0x80 && s < 0xc0 ? (s - 0x7f) * bank_width(banks, 0)
                                        : source_length(lengths, banks, s);
    }
    return total;
}

static void writes_length(Lengths *lengths, unsigned dst, unsigned bytes)
{
    if (dst < RS_REGISTERS) {
        lengths->reg[dst] = bytes < RS_VALUE_BYTES ? bytes : RS_VALUE_BYTES;
        lengths->assigned |= 1u << dst;
    }
}

/* The hash service rejects an oversize vector before digesting it. */
static unsigned padded_blocks(unsigned bytes)
{
    return (unsigned)units((bytes < 1024 ? bytes : 1024) + 9, 64);
}

static unsigned base_hash_work(Lengths *lengths, const Deques *banks, unsigned op,
                               unsigned dst, const uint8_t *p, unsigned rounds)
{
    unsigned bytes, work = 0;
    switch (op) {
    case OP_HASH:
        work = padded_blocks(vector_length(lengths, banks, p + 1));
        bytes = p[0];
        break;
    case OP_CHAIN: {
        unsigned width = 1 + (p[3] >> 5);
        bytes = 1 + (p[3] & 31);
        work = rounds * padded_blocks(vector_length(lengths, banks, p + 4) + width + bytes);
        break;
    }
    case OP_PATH: {
        unsigned width = 1 + (p[3] >> 5), depth = p[2] & 127, leaf = p[2] >> 7;
        bytes = 1 + (p[3] & 31);
        unsigned prefix = source_length(lengths, banks, p[0]) + 2 * width;
        work = depth * padded_blocks(prefix + 2 * bytes) + leaf * padded_blocks(prefix + bytes);
        break;
    }
    case OP_JOIN: bytes = vector_length(lengths, banks, p); break;
    case OP_READ: bytes = p[0]; break;
    case OP_SLICE: case OP_DIGITS: case OP_JOIN_BITS: bytes = p[3]; break;
    case OP_SUM_ABS: bytes = p[2]; break;
    case OP_SIGHASH: bytes = 32; break; /* The transaction digest is outside this counter. */
    default: return 0; /* VERIFY_EQUAL has no destination. */
    }
    writes_length(lengths, dst, bytes);
    return work;
}

static unsigned policy_hash_work(Lengths *lengths, const Deques *banks, unsigned kind,
                                 unsigned dst, RsSpan operands)
{
    const uint8_t *p = operands.data;
    unsigned bytes, work = 0;
    switch (kind) {
    case P_CONST: {
        Reader r = {operands, 0};
        uint64_t literal;
        if (!rs_compact(&r, &literal)) return 0; /* Already structurally checked. */
        bytes = literal <= RS_VALUE_BYTES ? (unsigned)literal : RS_VALUE_BYTES;
        break;
    }
    case P_RIPEMD160: case P_SHA1: case P_HASH160: case P_HASH256: {
        unsigned first = padded_blocks(source_length(lengths, banks, p[0]));
        switch (kind) {
        case P_RIPEMD160: work = 7 * first; break;
        case P_HASH160: work = first + 7; break;
        case P_HASH256: work = first + 1; break;
        default: work = first; break;
        }
        bytes = kind == P_HASH256 ? 32 : 20;
        break;
    }
    case P_ARG: bytes = RS_VALUE_BYTES; break;
    case P_MOVE: case P_INVERT: case P_BYTEREV: bytes = source_length(lengths, banks, p[0]); break;
    case P_AND: case P_OR: case P_XOR: {
        unsigned a = source_length(lengths, banks, p[0]), b = source_length(lengths, banks, p[1]);
        bytes = a > b ? a : b;
        break;
    }
    case P_MUL: writes_length(lengths, p[0], 8); /* fall through */
    case P_ADD: case P_SUB: case P_SIZE: case P_DEPTH: case P_LOAD32: case P_LOADCOMPACT:
    case P_UNPACK: bytes = 8; break;
    case P_PACK: case P_PACKCOMPACT: bytes = 9; break;
    case P_TRUTH: case P_NOT: case P_EQUAL: case P_LT: case P_NUMEQUAL: case P_BOOLAND:
    case P_BOOLOR: case P_BIP340SCHNORR: bytes = 1; break;
    case P_TAKE: case P_PEEK: bytes = bank_width(banks, 0); break;
    case P_FROMALT: bytes = bank_width(banks, 1); break;
    case P_SIGSITE:
        if (p[0] == SIGSITE_SAVE) writes_length(lengths, p[1], 4);
        return 0;
    default: return 0; /* Other assigned policy operations do not write registers. */
    }
    writes_length(lengths, dst, bytes);
    return work;
}

static void bank_lengths(Lengths *lengths, const Deques *banks, unsigned kind,
                         unsigned dst, const uint8_t *p)
{
    unsigned op = kind < 0xa0 ? (kind - 0x40) >> 4 : kind - 0xa0;
    unsigned id = kind < 0xa0 ? kind & 15 : p[0];
    if (op == 5) writes_length(lengths, dst, 8); /* COUNT */
    if (op == 0 || op == 3 || op == 4) writes_length(lengths, dst, bank_width(banks, id));
}

static void join_lengths(Lengths *left, const Lengths *right)
{
    for (unsigned i = 0; i < RS_REGISTERS; ++i) {
        if (left->reg[i] < right->reg[i]) left->reg[i] = right->reg[i];
    }
    left->read |= right->read;
    left->assigned &= right->assigned;
}

/* Each input actually consulted before a definite write must satisfy its
 * initial ceiling on the back edge. That makes the local estimate inductive.
 * The wide estimate in the same traversal is valid for arbitrary loop input. */
static bool loop_invariant(const Lengths *entry, const Lengths *exit)
{
    for (unsigned i = 0; i < RS_REGISTERS; ++i) {
        if ((exit->read & (1u << i)) && exit->reg[i] > entry->reg[i]) return false;
    }
    return true;
}
