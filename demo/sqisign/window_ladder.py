"""Check a fixed-position affine window sum for the SQIsign challenge kernel."""

import argparse
from contextlib import closing
import json
from pathlib import Path
import subprocess

from comb_basis import affine_x, div, mul, multiple, point_add, scale, short_basis, sub
from field_mul import PRIME, RADIX
from fixed_ladder import flat, merkle_levels, pair
from kummer import Schedule
from native_ladder import Differential, INTERPRETER, VECTOR, array_to_ring, field_batch, replay_cases


def packed(value):
    return b"".join((v * RADIX % PRIME).to_bytes(41, "big") for v in value)


def build_window(curve, first, step, bits, indices):
    """Retain the Merkle tree and just the requested affine points for this window."""
    needed = {}

    def leaves():
        point = first
        for index in range(1 << bits):
            if index in indices:
                needed[index] = point
            yield packed(point[0]) + packed(point[1])
            point = point_add(curve, point, step)

    levels = merkle_levels(leaves(), bits)
    openings = {}
    for index, point in needed.items():
        path = b"".join(level[(index >> height) ^ 1] for height, level in enumerate(levels[:-1]))
        openings[index] = point, path
    return levels[-1][0], openings


def fixture(basis, bits, scalars):
    curve, _, _, p, q = basis
    rounds = (128 + bits - 1) // bits
    four = multiple(curve, 4, p)
    initial = point_add(curve, p, four) if rounds % 2 else p
    points = dict.fromkeys(scalars, initial)
    streams = {k: bytearray(k.to_bytes(16, "little")) for k in scalars}
    roots = []
    for left in reversed(range(1, rounds + 1)):
        shift = (left - 1) * bits
        digits = {k: (k >> shift) % (1 << bits) for k in scalars}
        step = multiple(curve, 1 << shift, q)
        bias = (four[0], scale(-1, four[1])) if left % 2 else four
        root, openings = build_window(curve, bias, step, bits, set(digits.values()))
        roots.append(root)
        for k, digit in digits.items():
            point, path = openings[digit]
            x, y = points[k]
            u, v = point
            slope = div(sub(v, y), sub(u, x))
            nx = sub(sub(mul(slope, slope), x), u)
            points[k] = nx, sub(mul(slope, sub(x, nx)), y)
            streams[k].extend(packed(u) + packed(v) + path + packed(slope))
    return initial, roots, points, streams


def unpack(register):
    """Split a 41-byte residue into six 55-bit kernel limbs."""
    return f"""SLICE BITS r0 {register} 0 53 PAD 8;
        REPEAT(0..=4) {{ SLICE BITS[i] r1 {register} 53 55 PAD 8; JOIN r0 r0 r1; }}
        WRITE b3 r0;"""


def read_residue():
    # All bits after the high digit become bounded 55-bit limbs by construction.
    # Among encodings with high digit below D, p is the only value >= p.
    return f"""READ r12 41; SLICE BITS r0 r12 0 53 PAD 8;
        CONST r1 0x0006000000000000; LT r1 r0 r1; VERIFY r1;
        CONST r1 0x{PRIME.to_bytes(41, 'big').hex()}; EQUAL r1 r12 r1; NOT r1 r1; VERIFY r1;
        {unpack("r12")}"""


def assembly(basis, initial, roots, bits):
    _, curve_scale, shift, _, _ = basis
    s = Schedule(True, 6, fast=True)
    x, y, u, v, slope = [pair(s) for _ in range(5)]
    notes = {0: "# Subtract accumulator coordinates from the authenticated table point."}
    dx, dy = s.sub(u, x), s.sub(v, y)
    notes[len(s.calls)] = "# Form lambda * (u - x) for the slope equality in f4."
    product = s.mul(dx, slope)
    notes[len(s.calls)] = "# Compute x_next = lambda^2 - x - u on the short Weierstrass curve."
    nx = s.sub(s.sub(s.square(slope), x), u)
    notes[len(s.calls)] = "# Compute y_next = lambda * (x - x_next) - y."
    ny = s.sub(s.mul(slope, s.sub(x, nx)), y)
    loop, slots = field_batch(s, len(roots), 3, 4, flat((nx, ny, product, dy, dx)), notes)
    layout = s.layout

    # One iteration reads the selected table point, its Merkle path, and a
    # canonical affine slope. Only the root and the scalar determine the point.
    total_bits = bits * len(roots)
    padding = (total_bits + 7) // 8 - 16
    digit_start = (16 + padding) * 8 - total_bits
    prepare = f"""ROUTINE f3 {{
        {array_to_ring(0, 4)}
        # Select this fixed-position window's digit from the public challenge.
        SLICE BITS[i] r12 r14 {digit_start} {bits} PAD 8;
        # Authenticate (u,v) at the digit's index against this window's root.
        READ r13 164; HASH r0 32 r13; PATH r0 z0 r12 node:{bits} {(bits + 7)//8}:32 r0;
        BREAD r1 b5 i; VERIFY_EQUAL r0 r1;
        REPEAT(0..=3) {{ SLICE BYTES[i] r12 r13 0 41; {unpack("r12")} }}
        # Read and range-check both components of the supplied affine slope.
        REPEAT(0..=1) {{ {read_residue()} }}
    }}"""
    finish = f"""ROUTINE f4 {{
        # Require lambda * (u-x) = v-y and u != x before updating the accumulator.
        VERIFY_EQUAL r4 r6; VERIFY_EQUAL r5 r7;
        OR r8 r8 r9; CONST r9 0x{bytes(48).hex()}; EQUAL r8 r8 r9; NOT r8 r8; VERIFY r8;
        BWRITE b4 0 r0; BWRITE b4 1 r1; BWRITE b4 2 r2; BWRITE b4 3 r3;
    }}"""

    # Convert the supplied Montgomery x-coordinate to short Weierstrass x.
    check = Schedule(True, 6, fast=True)
    final, factor, offset, expected = [pair(check) for _ in range(4)]
    target = check.add(check.mul(factor, expected), offset)
    comparison, check_slots = field_batch(check, 1, 5, 6, flat((target, final)),
                                         {0: "# Recover the Montgomery kernel x via x_short = B*x_mont + shift."})
    read_expected = f"""ROUTINE f5 {{
        {array_to_ring(0, 2)} {array_to_ring(4, 4)}
        REPEAT(0..=1) {{ {read_residue()} }}
    }}"""

    bodies = [body.rstrip().removesuffix("}") + " WRITE b3 r0; }" for body in layout.bodies]
    init = []
    for index, value in enumerate((*initial, curve_scale, shift)):
        for j, v in enumerate(value):
            word = layout.digits(v * RADIX % PRIME)
            init.append(f"CONST r0 0x{word.hex()}; BWRITE b4 {2*index+j} r0;")
    for j, root in enumerate(roots):
        init.append(f"CONST r0 0x{root.hex()}; BWRITE b5 {j} r0;")
    if padding:
        init.append(f"JOIN r14 z{padding} r14;")
    return "\n".join([f"BUDGET 30000CU; {layout.banks} BANK b3 48:{max(slots, check_slots)};",
                      f"ARRAY b4 48:8; ARRAY b5 32:{len(roots)};", *bodies, prepare, finish, read_expected,
                      "ROUTINE f6 { VERIFY_EQUAL r0 r2; VERIFY_EQUAL r1 r3; }", "MAIN {",
                      "READ r14 16; BYTEREV r14 r14;", *init, loop, comparison, "}"])


def prepare(vector, bits):
    basis = short_basis(vector)
    curve, curve_scale, shift, p, q = basis
    signed = int.from_bytes(bytes.fromhex(vector["scalar_le"]), "little")
    cases = [("signed challenge", signed), ("zero", 0), ("one", 1), ("high bit", 1 << 127),
             ("all bits", (1 << 128) - 1)]
    initial, roots, points, streams = fixture(basis, bits, [k for _, k in cases])
    inputs = []
    for label, k in cases:
        expected = point_add(curve, p, multiple(curve, k, q))
        if points[k] != expected:
            raise ValueError("position table sum differs from the scalar multiplication")
        x = div(sub(expected[0], shift), curve_scale)
        if k == signed and x != affine_x(vector, "r"):
            raise ValueError("position table sum differs from the signed challenge ladder")
        inputs.append((label, bytes(streams[k]) + packed(x), True))

    data = inputs[0][1]
    slope_at = 16 + 164 + bits * 32
    for label, pos in [("changed scalar", 0), ("changed point", 16), ("changed path", 180),
                       ("changed slope", slope_at+40), ("changed kernel coordinate", len(data)-1)]:
        inputs.append((label, data[:pos] + bytes([data[pos] ^ 1]) + data[pos+1:], False))
    # p+s can yield the same modular arithmetic as s. Verify that canonical
    # decoding rejects these aliases before the field kernels see them.
    for label, pos in [("noncanonical slope", slope_at), ("noncanonical coordinate", len(data)-82)]:
        alias = PRIME + int.from_bytes(data[pos:pos+41], "big")
        inputs.append((label, data[:pos] + alias.to_bytes(41, "big") + data[pos+41:], False))
    return assembly(basis, initial, roots, bits), inputs


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bits", choices=(12, 16), default=16, type=int)
    cli.add_argument("--runs", type=int, default=1)
    cli.add_argument("--export", type=Path, help="write the fixed-key RegScript assembly")
    args = cli.parse_args()
    source, inputs = prepare(json.loads(VECTOR.read_text()), args.bits)
    if args.export:
        args.export.parent.mkdir(parents=True, exist_ok=True)
        args.export.write_text(source)
    library = Path("build/libregister.so")
    subprocess.run(["make", "-s", str(library)], cwd=INTERPRETER, check=True)
    with closing(Differential(INTERPRETER / library, False, False)) as vm:
        replay_cases(vm, source, inputs, f"{args.bits}-bit affine windows", args.runs)


if __name__ == "__main__":
    main()
