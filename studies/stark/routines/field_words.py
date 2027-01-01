"""Lower the Stwo trace's numerical values to the Register Script word ISA."""
from register_policy import PolicyOp, WordFormat, scalar_word, unpack_word
from stwo import (
    AUX, EMPTY, P, PRIME, TMP, Op, indexed_literal, lower as byte_op, policy_if, policy_op,
    slice_bits, unsigned_le, vector,
)


def call_operands(step, inputs, word_order):
    """Only numerical operands enter the ABI as words. Hash data stays opaque."""
    if step.op in ("add", "sub", "unsigned_sub", "mul", "mod", "lt", "le", "ge", "num_equal",
                   "field_routine", "hash_field", "unsigned_bytes", "subtract_if_ge"):
        return tuple(unpack_word(v.literal, WordFormat.SCRIPTNUM, word_order)
                     if v.literal is not None else v for v in inputs)
    return inputs


def lower(step, args, dsts, *, extract=slice_bits, branch=policy_if, policy_op=policy_op):
    op = step.op
    dst = dsts[0] if dsts else None
    a = args[0] if args else None
    if op == "loop_literal":
        return indexed_literal(dst, step.param, index_constant=scalar_word)
    if op == "read_num":
        return (policy_op(PolicyOp.LOAD32, dst) + policy_op(PolicyOp.LT, TMP, dst, PRIME)
                + policy_op(PolicyOp.VERIFY, 0, TMP))
    if op == "uint_le":
        return policy_op(PolicyOp.UNPACK, dst, a, WordFormat.UNSIGNED_LE)
    if op in ("hash_field", "unsigned_bytes"):
        fmt = WordFormat.SCRIPTNUM if op == "hash_field" else WordFormat.UNSIGNED_LE
        return policy_op(PolicyOp.PACK, dst, a, fmt)
    if op == "bit_window":
        return policy_op(PolicyOp.MOVE, dst, a)
    if op == "bit":
        return (slice_bits(dst, a, 63 - step.param, 1, 1)
                + policy_op(PolicyOp.BOOLOR, dst, dst, EMPTY))
    if op == "low_bits":
        return slice_bits(dst, a, 64 - step.param, step.param, 8)
    if op == "num_equal":
        code = bytearray()
        sources = list(args)
        for i, value in enumerate(step.inputs):
            if value.kind == "bool":
                reg = (AUX, TMP)[i]
                code.extend(policy_op(PolicyOp.UNPACK, reg, args[i], WordFormat.UNSIGNED_BE))
                sources[i] = reg
        return bytes(code) + byte_op(step, sources, dsts)
    if op == "not" and step.inputs[0].kind == "num":
        return policy_op(PolicyOp.NUMEQUAL, dst, a, EMPTY)
    if op in ("ordered_hash", "swap_if") and step.inputs[0].kind == "num":
        # Only canonical Boolean bytes enter IF. A word ending in 0x80
        # would have Script's negative-zero byte representation.
        is_zero = policy_op(PolicyOp.NUMEQUAL, AUX, a, EMPTY)
        if op == "ordered_hash":
            return is_zero + policy_if(AUX, vector(Op.HASH, dst, args[1], args[2]),
                                       vector(Op.HASH, dst, args[2], args[1]))
        x, y = dsts
        b, c = args[1:]
        return is_zero + policy_if(AUX, policy_op(PolicyOp.MOVE, x, b) + policy_op(PolicyOp.MOVE, y, c),
                                   policy_op(PolicyOp.MOVE, x, c) + policy_op(PolicyOp.MOVE, y, b))
    if op == "mod":
        value, modulus = step.inputs
        m = unsigned_le(modulus.literal)
        limit = unsigned_le(value.literal) if value.literal is not None else value.limit
        copy = b"" if a == dst else policy_op(PolicyOp.MOVE, dst, a)
        if limit < m:
            return copy
        if m != P:
            if m <= 0 or m.bit_count() != 1:
                raise ValueError("expected a power-of-two modulus")
            bits = m.bit_length() - 1
            return extract(dst, a, 64 - bits, bits, 8)
        if limit >= 1 << 62:
            raise ValueError("M31 fold exceeds proven range")
        if limit >= 2 * P:
            copy = (extract(TMP, a, 2, 31, 8) + policy_op(PolicyOp.AND, dst, a, PRIME)
                    + policy_op(PolicyOp.ADD, dst, dst, TMP))
        return (copy + policy_op(PolicyOp.LT, AUX, dst, PRIME)
                + branch(AUX, b"", policy_op(PolicyOp.SUB, dst, dst, PRIME)))
    return byte_op(step, args, dsts, policy_op=policy_op)
