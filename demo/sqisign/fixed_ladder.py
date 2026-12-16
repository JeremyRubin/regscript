"""Run a fixed-public-key SQIsign challenge comb on stock RegScript."""

import argparse
from contextlib import closing
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from comb_basis import ONE, affine_x, comb_table, div, multiple, point_add, short_basis, sub
from field_mul import PRIME, RADIX
from kummer import Schedule, field_layout
from native_ladder import Differential, INTERPRETER, VECTOR, array_to_ring, field_batch, replay_cases


def double(s, x, y, z, a, notes):
    """Jacobian doubling for short Weierstrass y^2 = x^3 + a*x + b."""
    def twice(v):
        return s.add(v, v)

    notes[len(s.calls)] = "# Double (X,Y,Z). Square each coordinate."
    xx, yy, zz = s.square(x), s.square(y), s.square(z)
    yyyy = s.square(yy)
    notes[len(s.calls)] = "# S = 4*X*Y^2 and M = 3*X^2 + a*Z^4."
    t = twice(s.sub(s.sub(s.square(s.add(x, yy)), xx), yyyy))
    m = s.add(s.add(twice(xx), xx), s.mul(a, s.square(zz)))
    notes[len(s.calls)] = "# Xd = M^2 - 2*S, Yd = M*(S-Xd) - 8*Y^4, Zd = 2*Y*Z."
    nx = s.sub(s.square(m), twice(t))
    ny = s.sub(s.mul(m, s.sub(t, nx)), twice(twice(twice(yyyy))))
    nz = s.sub(s.sub(s.square(s.add(y, z)), yy), zz)
    return nx, ny, nz


def mixed_add(s, x, y, z, tx, ty, notes):
    """Add an affine table point to a Jacobian point with different x."""
    notes[len(s.calls)] = "# Add table point (u,v). H = u*Z^2 - X and r = v*Z^3 - Y."
    zz = s.square(z)
    h = s.sub(s.mul(zz, tx), x)
    r = s.sub(s.mul(s.mul(zz, z), ty), y)
    hh = s.square(h)
    hhh, v = s.mul(h, hh), s.mul(x, hh)
    notes[len(s.calls)] = "# Xnew = r^2 - 2*V - H^3, Ynew = r*(V-Xnew) - Y*H^3, Znew = Z*H."
    nx = s.sub(s.sub(s.square(r), s.add(v, v)), hhh)
    ny = s.sub(s.mul(r, s.sub(v, nx)), s.mul(y, hhh))
    return nx, ny, s.mul(z, h)


def pair(s):
    return s.allocate(), s.allocate()


def flat(pairs):
    return [slot for coordinate in pairs for slot in coordinate]


def encode(layout, value):
    return b"".join(layout.digits(v * RADIX % PRIME) for v in value)


def point_table(basis, teeth):
    a, _, _, p, q = basis
    # Four tightly packed canonical Montgomery residues per affine point.
    return [b"".join((v * RADIX % PRIME).to_bytes(41, "big") for coord in point for v in coord)
            for point in comb_table(a, p, q, teeth)]


def merkle_levels(table, teeth):
    # Matches PATH's (height, absolute parent index) address at every level.
    width = (teeth + 7) // 8
    levels = [[sha256(point).digest() for point in table]]
    for h in range(1, teeth + 1):
        children = levels[-1]
        levels.append([sha256(h.to_bytes(width, "big") + (i//2).to_bytes(width, "big")
                              + children[i] + children[i+1]).digest()
                       for i in range(0, len(children), 2)])
    return levels


def assemble_comb(basis, teeth, table, mode, levels, fast):
    a, scale, shift, p, _ = basis
    columns = (128 + teeth - 1) // teeth
    s = Schedule(True, 6, fast)
    x, y, z, coef, tx, ty = [pair(s) for _ in range(6)]
    notes = {}
    doubled = double(s, x, y, z, coef, notes)
    result = mixed_add(s, *doubled, tx, ty, notes)
    loop, slots = field_batch(s, columns, 3, 4, flat(result), notes)
    layout = s.layout
    w = layout.width

    # Most significant column first. SLICE[i] advances by one bit in each
    # tooth. The last tooth may extend into zero padding above bit 127.
    padded_bytes = (teeth * columns + 7) // 8
    digit = ["MOVE r12 z8;"]
    for j in reversed(range(teeth)):
        start = 8 * padded_bytes - (j + 1) * columns
        digit.append(f"SLICE BITS[i] r0 r14 {start} 1 PAD 8; JOIN_BITS r12 r12 r0 1 8;")

    if mode == "merkle":
        root = levels[-1][0]
        lookup = (f"READ r13 164; HASH r0 32 r13; PATH r0 z0 r12 node:{teeth} {(teeth+7)//8}:32 r0; "
                  f"VERIFY_EQUAL r0 0x{root.hex()};")
    elif mode == "hashes":
        lookup = "READ r13 164; HASH r0 32 r13; BREAD r1 b5 r12; VERIFY_EQUAL r0 r1;"
    else:
        lookup = "BREAD r13 b5 r12;"
    prepare = "\n".join(["ROUTINE f3 {", array_to_ring(0, 8), *digit, lookup, f"""
        REPEAT(0..=3) {{
          SLICE BYTES[i] r12 r13 0 41;
          SLICE BITS r0 r12 0 53 PAD 8;
          REPEAT(0..=4) {{ SLICE BITS[i] r1 r12 53 55 PAD 8; JOIN r0 r0 r1; }}
          WRITE b3 r0;
        }}
    }}"""])
    finish = "ROUTINE f4 {\n" + "\n".join(f"BWRITE b4 {i} r{i};" for i in range(6)) + "\n}"

    # Check the affine Montgomery x-coordinate by cross multiplication.
    # The checker reads its expected value only after all comb rounds.
    check = Schedule(True, 6, fast)
    x, z, scale_slot, shift_slot, expected = [pair(check) for _ in range(5)]
    zz = check.square(z)
    numerator = check.sub(x, check.mul(shift_slot, zz))
    right = check.mul(check.mul(scale_slot, zz), expected)
    comparison, end_slots = field_batch(check, 1, 5, 6, flat((numerator, right)), {})
    mask = ((2**55-1).to_bytes(8, "big") * 6).hex()
    load_expected = f"""ROUTINE f5 {{
      BREAD r1 b4 4; BREAD r2 b4 5; OR r1 r1 r2;
      CONST r3 0x{bytes(w).hex()}; EQUAL r1 r1 r3; NOT r1 r1; VERIFY r1;
      {array_to_ring(0, 2)} {array_to_ring(4, 2)} {array_to_ring(8, 4)}
      CONST r9 0x{mask}; CONST r10 0x{layout.digits(PRIME).hex()};
      CONST r11 0x0006000000000000;
      REPEAT(0..=1) {{
        READ r0 {w}; AND r1 r0 r9; VERIFY_EQUAL r1 r0;
        SLICE BYTES r1 r0 0 8; LT r1 r1 r11; VERIFY r1;
        EQUAL r1 r0 r10; NOT r1 r1; VERIFY r1; WRITE b3 r0;
      }}
    }}"""
    # The leaf binds the public-key constants and the selected table representation.
    init = []
    for i, value in enumerate((*p, ONE, a, scale, shift)):
        for part, v in enumerate(value):
            data = layout.digits(v * RADIX % PRIME)
            init.append(f"CONST r0 0x{data.hex()}; BWRITE b4 {2*i+part} r0;")
    table_bank = ""
    if mode != "merkle":
        table_bank = f"ARRAY b5 {32 if mode == 'hashes' else 164}:{1<<teeth};"
        for i, point in enumerate(table):
            data = sha256(point).digest() if mode == "hashes" else point
            init.append(f"CONST r0 0x{data.hex()}; BWRITE b5 {i} r0;")
    if padded_bytes > 16:
        init.append(f"JOIN r14 z{padded_bytes-16} r14;")
    routines = "\n".join(body.rstrip().removesuffix("}") + " WRITE b3 r0; }" for body in layout.bodies)
    return "\n".join([f"BUDGET 4000000CU; {layout.banks} BANK b3 {w}:{max(slots,end_slots)};",
                      f"ARRAY b4 {w}:12; {table_bank}", routines, prepare, finish,
                      load_expected, "ROUTINE f6 { VERIFY_EQUAL r0 r2; VERIFY_EQUAL r1 r3; }",
                      "MAIN {", "READ r14 16; BYTEREV r14 r14;", *init, loop, comparison, "}", ""])


def cases(basis, vector, layout, teeth, table, mode, levels):
    a, scale, shift, p, q = basis
    signed = int.from_bytes(bytes.fromhex(vector["scalar_le"]), "little")

    def expected_x(k):
        r = point_add(a, p, multiple(a, k, q))
        return div(sub(r[0], shift), scale)

    if expected_x(signed) != affine_x(vector, "r"):
        raise ValueError("affine fixed-key reference differs from the signed challenge output")

    def argument(k, x):
        proof = bytearray(k.to_bytes(16, "little"))
        if mode != "inline":
            columns = (128 + teeth - 1) // teeth
            for col in reversed(range(columns)):
                digit = sum(((k >> (col + j*columns)) & 1) << j for j in range(teeth))
                proof.extend(table[digit])
                for layer in levels[:-1]:
                    proof.extend(layer[digit ^ 1])
                    digit >>= 1
        return bytes(proof) + encode(layout, x)

    signed_stream = argument(signed, affine_x(vector, "r"))
    yield "signed challenge", signed_stream, True
    for name, k in (("zero", 0), ("one", 1), ("high bit", 1<<127), ("all bits", (1<<128)-1)):
        yield name, argument(k, expected_x(k)), True
    yield "altered challenge", bytes([signed_stream[0] ^ 1]) + signed_stream[1:], False
    yield "altered coordinate", signed_stream[:-1] + bytes([signed_stream[-1] ^ 1]), False
    yield "noncanonical coordinate", signed_stream[:-96] + layout.digits(PRIME) + signed_stream[-48:], False
    if mode != "inline":
        yield "changed challenge with valid openings", argument(signed ^ 1, affine_x(vector, "r")), False
        yield "altered table opening", signed_stream[:16] + bytes([signed_stream[16] ^ 1]) + signed_stream[17:], False
    if levels:
        start = 16 + 164
        yield "altered Merkle sibling", (signed_stream[:start] + bytes([signed_stream[start] ^ 1])
                                        + signed_stream[start+1:]), False


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--teeth", type=int, choices=range(2, 17), default=4, help="bits processed per round")
    cli.add_argument("--runs", type=int, default=1, help="number of signed runs for the median time")
    cli.add_argument("--export", type=Path, help="save the emitted assembly to this file")
    cli.add_argument("--table", choices=("inline", "hashes", "merkle"), default="inline",
                     help="embed the points, their hashes, or one addressed Merkle root")
    cli.add_argument("--fast", action="store_true", help="use the optimized six-limb arithmetic routines")
    args = cli.parse_args()
    if args.table != "merkle" and args.teeth > 6:
        cli.error("use --table merkle for a table larger than 64 embedded entries")
    vector = json.loads(VECTOR.read_text())
    basis = short_basis(vector)
    table = point_table(basis, args.teeth)
    levels = merkle_levels(table, args.teeth) if args.table == "merkle" else []
    source = assemble_comb(basis, args.teeth, table, args.table, levels, args.fast)
    if args.export:
        args.export.parent.mkdir(parents=True, exist_ok=True)
        args.export.write_text(source)
    library = Path("build/libregister.so")
    subprocess.run(["make", "-s", str(library)], cwd=INTERPRETER, check=True)
    with closing(Differential(INTERPRETER / library, False, False)) as vm:
        replay_cases(vm, source, cases(basis, vector, field_layout(6), args.teeth, table, args.table, levels),
                     f"{args.teeth}-tooth comb ({args.table})", args.runs)


if __name__ == "__main__":
    main()
