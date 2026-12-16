"""Six-limb SQIsign Level I Montgomery product for RegScript."""

from random import Random

from field_mul import (PRIME, RADIX, assemble_program, encode_program, execute_register,
                       make_p2mr_transaction, DEQUE_LEAF_VERSION)

# f0 takes r0 and r1 as six big-endian 55-bit limbs in eight-byte slots.
# It returns the canonical Montgomery product in r0 and uses r0-r14.
BANKS = "ARRAY b0 8:6; ARRAY b1 8:6;"
LIMB_BITS = 55


def digits(value):
    mask = (1 << LIMB_BITS) - 1
    return b"".join(((value >> shift) & mask).to_bytes(8, "big")
                    for shift in range(275, -1, -55))


def routine():
    # Accumulate the low and high 55 bits of each product separately.
    # There are at most seven products per column, each < B^2, including
    # one reduction product. Both accumulators and the carry fit a word.
    code = ["ROUTINE f0 {",
            "REPEAT(0..=5) { SLICE BYTES[i] r7 r1 0 8; BWRITE b0 5-i r7; }"]
    for i in range(5, -1, -1):
        code.append(f"SLICE BYTES r{i} r0 {8*(5-i)} 8; JOIN_BITS r{i} r{i} z0 9 8;")
    code += ["CONST r10 0x007fffffffffffff;", "CONST r13 0x0c00000000000000;",
             "MOVE r12 z8;"]

    def term(a, b, first):
        # With a pre-shifted by nine, MUL writes floor(a*b/B) directly
        # to its high register and the low digit left-aligned to its low.
        high = "r9" if first else "r7"
        low = "r8" if first else "r6"
        code.extend([f"MUL r6 {high} {a} {b};",
                     f"SLICE BITS {low} r6 0 55 PAD 8;"])
        if first:
            code.append("ADD r8 r8 r12;")
        else:
            code.extend(["ADD r9 r9 r7;", "ADD r8 r8 r6;"])

    # B = 2^55 and p = (3*2^49)*B^5 - 1. Cancelling low digit m
    # therefore contributes the extra term (3*2^49)*m five columns later.
    for col in range(11):
        terms = [(f"r{i}", f"b0[{col-i}]")
                 for i in reversed(range(6)) if 0 <= col-i < 6]
        if col >= 5:
            terms.insert(0, ("r13", f"b1[{col-5}]"))
        for idx, (a, b) in enumerate(terms):
            term(a, b, idx == 0)
        code += ["SLICE BITS r12 r8 0 9 PAD 8;", "ADD r12 r12 r9;",
                 "AND r8 r8 r10;", f"BWRITE b1 {col % 6} r8;"]

    return "\n".join([*code, correction("b1"), "}"])


def correction(bank):
    # u < p + p^2/R < 2p. Exactly u=p is impossible: for nonzero
    # operands, p does not divide their product; a zero input gives u=0.
    # Thus u needs correction exactly when its high digit reaches 3*2^49.
    return f"""
      BWRITE {bank} 5 r12; CONST r13 0x0006000000000000;
      LT r2 r12 r13; NOT r2 r2;
      IF r2 {{
        SUB r12 r12 r13; BWRITE {bank} 5 r12; ADD r4 b1 b0;
        REPEAT(0..=5) {{
          BREAD r2 {bank} i; ADD r4 r4 r2; AND r5 r4 r10;
          BWRITE {bank} i r5; SLICE BITS r4 r4 0 9 PAD 8;
        }}
      }}
      JOIN r0 {bank}[5] {bank}[4] {bank}[3] {bank}[2] {bank}[1] {bank}[0];
    """


def batch_program():
    # Cursor ages walk the same columns as f0. This shares the
    # four-instruction product body across all thirty-six products.
    code = ["""
      BUDGET 10000CU; ARRAY b0 8:6; ARRAY b1 8:6; ARRAY b2 8:6;
      ROUTINE f0 { MUL r6 r7 r0 r1; SLICE BITS r6 r6 0 55 PAD 8; ADD r8 r8 r6; ADD r9 r9 r7; }
      ROUTINE f1 {
        AND r7 r8 r10; BWRITE b2 r4 r7; ADD r4 r4 b1;
        SLICE BITS r8 r8 0 9 PAD 8; ADD r8 r8 r9; MOVE r9 z8;
      }
      ROUTINE f2 { MUL r6 r7 r13 r0; SLICE BITS r6 r6 0 55 PAD 8; ADD r8 r8 r6; ADD r9 r9 r7; }
      ROUTINE f3 { MOVE r4 z8; }
      MAIN {
        READ r0 48; READ r1 48;
        REPEAT(0..=5) {
          SLICE BYTES[i] r7 r1 0 8; BWRITE b1 5-i r7;
          SLICE BYTES[i] r7 r0 0 8; JOIN_BITS r7 r7 z0 9 8; BWRITE b0 5-i r7;
        }
        MOVE r4 z8; MOVE r8 z8; MOVE r9 z8;
        CONST r10 0x007fffffffffffff; CONST r13 0x0c00000000000000;
        BATCH(0..=0, f0:2, f1:0, f2:1, f3:0, c0:b0, c1:b1, c2:b2) {
    """]
    cursors = [0, 0, 0]

    def operand(cursor, age):
        delta = age - cursors[cursor]
        cursors[cursor] = age
        return f"c{cursor}{delta:+d}" if delta else f"c{cursor}"

    for col in range(11):
        if col == 6:
            code.append("INVOKE f3;")
        for i in range(max(0, col - 5), min(5, col) + 1):
            code.append(f"INVOKE f0 {operand(0, i)} {operand(1, col-i)};")
        if col >= 5:
            code.append(f"INVOKE f2 {operand(2, col-5)};")
        code.append("INVOKE f1;")
    return assemble_program("\n".join([*code, "} MOVE r12 r8;", correction("b2"),
                                       "READ r1 48; VERIFY_EQUAL r0 r1; }"]))


def replay(label, program):
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
    rng = Random(324)
    inputs = [0, 1, PRIME - 2, PRIME - 1, (1 << 275) - 1, 1 << 275]
    cases = [(a, b) for a in inputs for b in inputs]
    cases.extend((rng.randrange(PRIME), rng.randrange(PRIME)) for _ in range(128))
    inverse = pow(RADIX, -1, PRIME)
    costs = []
    for a, b in cases:
        stream = digits(a) + digits(b) + digits(a * b * inverse % PRIME)
        result = execute_register(program, [stream], tx.control_block, sighash_context=tx.context)
        costs.append(result.budget_spent)
    print(f"{label}: {len(cases)} products checked; {len(program)} raw / "
          f"{len(encode_program(program))} tagged program bytes; {min(costs)}-{max(costs)} ticks")


if __name__ == "__main__":
    direct = assemble_program(f"BUDGET 10000CU; {BANKS} {routine()} MAIN {{ "
                              "READ r0 48; READ r1 48; CALL f0; READ r1 48; VERIFY_EQUAL r0 r1; }")
    replay("routine", direct)
    replay("batch", batch_program())
