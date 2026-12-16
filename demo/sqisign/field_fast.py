"""Six-limb SQIsign Level I Montgomery product for RegScript."""

from operator import add, sub
from random import Random

from field_mul import (PRIME, RADIX, assemble_program, encode_program, execute_register,
                       make_p2mr_transaction, DEQUE_LEAF_VERSION)

# f0 takes r0 and r1 as six big-endian 55-bit limbs in eight-byte slots.
# It returns the canonical Montgomery product in r0 and preserves r14.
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



def row_routine(*, lazy=False):
    """Integrated Montgomery product using seven rotating column registers."""
    code = ["ROUTINE f0 {"]
    if lazy:
        code.append("ADD r14 b0 b0;")
    # Keeping three right digits in registers leaves room for all seven
    # columns of a row. Only the other three digits need a bank read.
    for j in range(6):
        if j < 3:
            code.append(f"SLICE BYTES r8 r1 {8*(5-j)} 8; BWRITE b0 {j} r8;")
        else:
            code.append(f"SLICE BYTES r{8+j} r1 {8*(5-j)} 8;")

    columns = list(range(1, 8))
    empty = set(columns)

    def accumulate(j, left, right):
        low, high = columns[j:j+2]
        # The first term may write directly into an empty column.
        high_dst = high if high in empty else 9
        code.append(f"MUL r8 r{high_dst} {left} {right};")
        if high not in empty:
            code.append(f"ADD r{high} r{high} r9;")
        low_dst = low if low in empty else 8
        code.append(f"SLICE BITS r{low_dst} r8 0 55 PAD 8;")
        if low not in empty:
            code.append(f"ADD r{low} r{low} r8;")
        empty.difference_update((low, high))

    for i in range(6):
        code.append(f"SLICE BYTES r10 r0 {8*(5-i)} 8;")
        if lazy:
            code.append("ADD r10 r10 r14; MUL r10 r14 r10 b2[0];")
        else:
            code.append("JOIN_BITS r10 r10 z0 9 8;")
        for j in range(6):
            right = f"b0[{j}]" if j < 3 else f"r{8+j}"
            accumulate(j, "r10", right)
        # T += a[i]*b. To cancel its low digit m, add m*p and advance
        # by one radix digit. The high part of m*p feeds columns 5 and
        # 6. At most fourteen 55-bit partials ever occupy one column.
        low, next_low = columns[:2]
        code.append(f"SLICE BITS r8 r{low} 0 9 PAD 8; ADD r{next_low} r{next_low} r8;")
        code.append(f"SLICE BITS r{low} r{low} 9 55 PAD 8; CONST r10 0x0c00000000000000;")
        accumulate(5, "r10", f"r{low}")
        columns = columns[1:] + columns[:1]
        empty.add(low)

    for low, high in zip(columns[:5], columns[1:]):
        code.append(f"SLICE BITS r8 r{low} 0 9 PAD 8; ADD r{high} r{high} r8;")
        code.append(f"SLICE BITS r{low} r{low} 9 55 PAD 8;")
    top = columns[5]
    if lazy:
        # The caller bounds each digit by 18 times the corresponding digit
        # of p. b2[0] is 512. MUL by 512 both shifts the left digit and
        # carries its excess into the next digit. Right digits may remain
        # redundant. The normalized top of the product is below 17*D.
        code.extend(["CONST r13 0x0006000000000000;", f"LT r8 r{top} r13; NOT r8 r8; IF r8 {{",
                     f"SLICE BITS r8 r{top} 0 15 PAD 8; CONST r10 0x00000000000000ab;",
                     "MUL r8 r9 r8 r10; SLICE BITS r8 r8 0 55 PAD 8;",
                     f"MUL r9 r10 r8 r13; SUB r{top} r{top} r9; ADD r{columns[0]} r{columns[0]} r8;"])
        for low, high in zip(columns[:5], columns[1:]):
            code.extend([f"SLICE BITS r8 r{low} 0 9 PAD 8; TRUTH r8 r8; IF r8 {{",
                         f"SLICE BITS r{low} r{low} 9 55 PAD 8; ADD r{high} r{high} b1;"])
        code.extend([f"NUMEQUAL r8 r{top} r13; IF r8 {{ MOVE r{top} z8; ADD r{columns[0]} r{columns[0]} b1; }}",
                     "}" * 6, "JOIN r0 " + " ".join(f"r{i}" for i in reversed(columns[:6])) + "; }"])
        return "\n".join(code)
    # As in correction(), the normalized product cannot be exactly p.
    code.extend(["CONST r13 0x0006000000000000;", f"LT r8 r{top} r13; NOT r8 r8; IF r8 {{",
                 f"SUB r{top} r{top} r13; ADD r8 b1 b0;"])
    for low in columns[:5]:
        code.append(f"ADD r{low} r{low} r8; SLICE BITS r8 r{low} 0 9 PAD 8;")
        code.append(f"SLICE BITS r{low} r{low} 9 55 PAD 8;")
    result = " ".join(f"r{slot}" for slot in reversed(columns[:6]))
    code.extend([f"ADD r{top} r{top} r8; }}", f"JOIN r0 {result}; }}"])
    return "\n".join(code)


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


def linear_routine(number, subtract, *, fast=False):
    """Add or subtract canonical operands from r0,r1, preserving r12-r14."""
    # Store the six result limbs in registers r2-r7, low to high.
    # Addition starts with a carry of one: if the high limb reaches D,
    # subtract D*B^5 to get (a+b)-p directly, including a+b=p.
    # A negative subtraction adds p = D*B^5-1. Each operation thus has
    # one branch requiring a decrement through the low limbs.
    code = [f"ROUTINE f{number} {{"]
    if not fast:
        code.append("CONST r10 0x007fffffffffffff;")
    code.append("CONST r11 0x0006000000000000;")
    if subtract:
        code.append("ADD r9 b0 b0;" if fast else "MOVE r9 z8;")
    else:
        code.append("ADD r9 b1 b0;")
    operation = "SUB" if subtract else "ADD"
    for i in range(6):
        offset = 8 * (5 - i)
        digit = f"r{2+i}"
        code.extend([f"SLICE BYTES {digit} r0 {offset} 8;",
                     f"SLICE BYTES r8 r1 {offset} 8;",
                     f"{operation} {digit} {digit} r8;",
                     f"{operation} {digit} {digit} r9;"])
        if i < 5:
            # The sign bit gives the borrow. Nonnegative sums give their
            # carry in bit 55. The result limb uses just the low 55 bits.
            width = 1 if subtract else 9
            code.append(f"SLICE BITS r9 {digit} 0 {width} PAD 8;")
            code.append(f"SLICE BITS {digit} {digit} 9 55 PAD 8;" if fast else f"AND {digit} {digit} r10;")
    if subtract:
        code += ["LT r9 r7 b0; IF r9 { ADD r7 r7 r11;"]
    else:
        code += ["LT r9 r7 r11; IF r9 {"]
    # A borrow into the next limb is needed only if every lower
    # limb was zero. The propagated borrow is always 0 or 1.
    if fast:
        # A nonzero digit absorbs the borrow. The nested arms propagate
        # it precisely across the initial run of zero low digits.
        for i in range(2, 7):
            code.extend([f"SUB r{i} r{i} b1;", f"LT r9 r{i} b0;",
                         f"IF r9 {{ SLICE BITS r{i} r{i} 9 55 PAD 8;"])
        code.extend(["SUB r7 r7 b1;", "}" * 5])
    else:
        code.append("SUB r2 r2 b1;")
        for i in range(2, 7):
            code.extend([f"SLICE BITS r9 r{i} 0 1 PAD 8;", f"AND r{i} r{i} r10;",
                         f"SUB r{i+1} r{i+1} r9;"])
    code.append("}" if subtract else "} ELSE { SUB r7 r7 r11; }")
    code.extend(["JOIN r0 r7 r6 r5 r4 r3 r2;", "}"])
    return "\n".join(code)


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


def replay(label, program, operation):
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
    rng = Random(324)
    inputs = [0, 1, PRIME - 2, PRIME - 1]
    for bit in range(55, 276, 55):
        inputs.extend([(1 << bit) - 1, 1 << bit, (1 << bit) + 1])
    cases = [(a, b) for a in inputs for b in inputs]
    cases.extend((PRIME - a, a) for a in inputs if a)
    cases.extend((rng.randrange(PRIME), rng.randrange(PRIME)) for _ in range(200))
    costs = []
    for a, b in cases:
        stream = digits(a) + digits(b) + digits(operation(a, b) % PRIME)
        result = execute_register(program, [stream], tx.control_block, sighash_context=tx.context)
        costs.append(result.budget_spent)
    print(f"{label}: {len(cases)} results checked; {len(program)} raw / "
          f"{len(encode_program(program))} tagged program bytes; {min(costs)}-{max(costs)} ticks")


def check_callers_registers(multiplier, fast=False):
    code = (f"BUDGET 10000CU; {BANKS} {multiplier} "
            f"{linear_routine(1, False, fast=fast)} {linear_routine(2, True, fast=fast)} "
            "MAIN { CONST r14 0xcafe; READ r0 48; READ r1 48; CALL f0; VERIFY_EQUAL r14 0xcafe; "
            "CONST r12 0x12; CONST r13 0x13; READ r0 48; READ r1 48; CALL f1; "
            "VERIFY_EQUAL r12 0x12; VERIFY_EQUAL r13 0x13; VERIFY_EQUAL r14 0xcafe; "
            "READ r0 48; READ r1 48; CALL f2; "
            "VERIFY_EQUAL r12 0x12; VERIFY_EQUAL r13 0x13; VERIFY_EQUAL r14 0xcafe; }")
    program = assemble_program(code)
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
    for a, b in ((1, PRIME - 1), (PRIME - 1, 2)):
        execute_register(program, [(digits(a) + digits(b)) * 3], tx.control_block,
                         sighash_context=tx.context)


if __name__ == "__main__":
    main = "MAIN { READ r0 48; READ r1 48; CALL f0; READ r1 48; VERIFY_EQUAL r0 r1; }"
    direct = assemble_program(f"BUDGET 10000CU; {BANKS} {routine()} {main}")
    inverse = pow(RADIX, -1, PRIME)

    def product(a, b):
        return a * b * inverse

    replay("routine", direct, product)
    replay("rows", assemble_program(f"BUDGET 10000CU; {BANKS} {row_routine()} {main}"), product)
    replay("batch", batch_program(), product)
    for name, operation in (("addition", add), ("subtraction", sub)):
        for fast in (False, True):
            body = linear_routine(0, operation == sub, fast=fast)
            program = assemble_program(f"BUDGET 10000CU; {body} {main}")
            replay(("early-borrow " if fast else "") + name, program, operation)
    check_callers_registers(routine())
    check_callers_registers(row_routine(), fast=True)
