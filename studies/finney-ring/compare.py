"""Compile matched bounded-stack and circular-history Finney-384 verifiers."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / path) for path in ("demo", "studies", "studies/stark")]

import finney384 as curve
import finney_field as field
import finney_mul as mul
import finney_register as finney
from finney_circular_buffers import execute as execute_bounded
from finney_spend import TEST_SECRET, _signed
from ladder import parse, wire
from register_fips205 import BYTE_UNITS, emit
from register_policy import PolicyOp as P
from register_vm import Op, _Machine, policy_const, policy_op, register_work_budget
from routines.compiler import varuint
from script_vm import ScriptFailure, witness_size

from arithmetic import DIGITS, POINTS, execute_ring, read, ring_chord, ring_header, write


def stack_chord():
    # x dies at MUL and the low half dies at the first ADD. Reuse them for
    # the sum and the overflow bit. The row index dies before the first MUL.
    product_registers = (7, 8, 9, 10, 11, 9, 10, 12, 13, 9, 7)
    # r3 holds the second input's y until the first linear correction. All
    # later columns can overwrite it, leaving the other coordinates intact.
    column_registers = (7, 8, 9, 10, 11, 12, 13, 3)
    body = bytearray(field._canonical(4) + field._canonical(5))
    body.extend(policy_op(P.EQUAL, 8, 0, 2) + policy_op(P.NOT, 8, 8) + policy_op(P.VERIFY, 0, 8))
    body.extend(emit(Op.READ, 6, 48) + field._canonical(6) + mul.slope_limbs())
    for difference, linear in (((2, 0), [(1, 3), (-1, 1)]),
                               (None, [(1, 0), (1, 2), (1, 4)]),
                               ((0, 4), [(1, 1), (1, 5)])):
        square = difference is None
        if not square:
            body.extend(mul._difference(*difference))
        body.extend(mul._corrections(square, linear))
        body.extend(mul._product_words(square, registers=product_registers))
        body.extend(mul._verify_columns(registers=column_registers))
        if not square:
            body.extend(mul.drop_limbs(7))
    return bytes(body) + mul.drop_limbs(7)


def opening(tables, roots, index, digest):
    window = tables.windows[index]
    path = finney._open_path(window.bits, (2, 3))
    if roots == "individual":
        return path + finney._verify_literal(7, window.root)
    if roots == "blocks":
        # Check the same root immediately after PATH. Four adjacent literals
        # share one load and their offsets fit in an ordinary byte SLICE.
        load = b""
        if index % 4 == 0:
            block = b"".join(w.root for w in tables.windows[index:index + 4])
            load = policy_const(14, block)
        return (load + path + finney._byte_slice(8, 14, 32 * (index % 4), 32)
                + emit(Op.VERIFY_EQUAL, 7, 8))
    init = policy_const(14, b"") if index == 0 else b""
    check = finney._verify_literal(14, digest) if index + 1 == len(tables.windows) else b""
    return init + path + emit(Op.HASH, 14, 32, 2, 14, 7) + check


def compile_program(tables, layout, roots):
    """Return the full committed bytes, the start of the body and storage bytes."""
    if roots not in ("individual", "blocks", "folded") or layout not in ("stacks", "rings", "fused"):
        raise ValueError("unknown experiment")
    in_register = roots == "individual"
    if layout == "stacks":
        # The main peak is 24 words. Three 48-byte items and 36 eight-byte
        # temporaries can coexist on the alternate stack, with a u16 per item.
        alt = 3 * 50 + 36 * 10 + (0 if in_register else 98)
        header = bytes(varuint(8) + varuint(24) + varuint(0) + varuint(alt))
        payload = 24 * 8 + alt
        chord = stack_chord()

        def put_long(src):
            return policy_op(P.TOALT, 0, src)

        def get_long(dst, age):
            return policy_op(P.FROMALT, dst)

        put_digits = put_long

        def get_digits(dst):
            return policy_op(P.FROMALT, dst)
    else:
        banks = [(8, 6), (8, 25), (8, 6), (8, 6), (48, 3)]
        if not in_register:
            banks.append((96, 1))
        payload = sum(width * slots for width, slots in banks)
        header = ring_header(banks)
        chord = ring_chord(inline=layout == "fused")

        def put_long(src):
            return write(POINTS, src)

        def get_long(dst, age):
            return read(dst, POINTS, age)

        def put_digits(src):
            return write(DIGITS, src)

        def get_digits(dst):
            return read(dst, DIGITS, 0)

    digits = 14 if in_register else 8
    chunks = [
        emit(Op.READ, 0, 48), emit(Op.READ, 1, 48), finney._less_than_order(1),
        put_long(0), policy_op(P.MOVE, 7, 1), finney.challenge_program(tables.public),
        emit(Op.JOIN, digits, 2, 0, 7), emit(Op.READ, 6, 1),
        finney._opening(tables.offsets.root, 8, (0, 1, 2, 3)), put_long(2), put_long(3),
    ]
    if not in_register:
        chunks.append(put_digits(digits))
    digest = b""
    if roots == "folded":
        for window in tables.windows:
            digest = sha256(digest + window.root).digest()
    width = tables.bits // 8
    for i in range(len(tables.windows)):
        if not in_register:
            chunks.append(get_digits(digits))
        # The low window of challenge || s is always at the same offset.
        # A zero-extending SLICE discards it and shifts in zeros on the left.
        chunks.extend((finney._byte_slice(6, digits, 96 - width, width),
                       emit(Op.SLICE, digits, BYTE_UNITS | digits, 0, 96 - width, 96)))
        if not in_register:
            chunks.append(put_digits(digits))
        chunks.extend((opening(tables, roots, i, digest), emit(Op.READ, 4, 48),
                       emit(Op.READ, 5, 48), chord, policy_op(P.MOVE, 0, 4), policy_op(P.MOVE, 1, 5)))
    if layout == "stacks" and not in_register:
        chunks.append(get_digits(digits))
    chunks.extend((get_long(3, 0), get_long(2, 1), get_long(4, 2), emit(Op.READ, 5, 48), chord,
                   finney._byte_slice(6, 5, 47, 1), emit(Op.SLICE, 6, 6, 7, 1, 1),
                   finney._verify_literal(6, b"\x00")))
    return header + b"".join(chunks), len(header), payload


def verify(tables, layout, code, start):
    tx, _, _, stream = _signed(tables, code, None)
    leaf = tx.context.authenticate_leaf(code, tx.control_block)
    budget = register_work_budget(witness_size([*stream, code, tx.control_block]))
    original = finney.program(tables)
    control = _Machine(stream, tx.context, leaf, None, budget, research=False)
    control.run(original, 0, len(original))
    control.finish()

    def run(items):
        if layout == "stacks":
            return execute_bounded(code, code[start:], "lifos", tx, items)[1:]
        machine = execute_ring(code, items, tx)
        return machine.dispatched, machine.calls, machine.blocks

    counters = run(stream)
    # A changed scalar or an edited sibling does not alter byte widths.
    # Change early and late siblings to exercise the folded commitment.
    first = 2 * curve.WIDTH + 1 + 4 * curve.WIDTH + 8 * 32 + 2 * curve.WIDTH
    step = 4 * curve.WIDTH + tables.bits * 32 + curve.WIDTH + 3 * (curve.WIDTH + 1)
    for at in (2 * curve.WIDTH - 1, first, first + step * (len(tables.windows) - 1)):
        bad = bytearray(stream[0])
        bad[at] ^= 1
        try:
            run([bytes(bad)])
        except ScriptFailure as err:
            if str(err) != "register equality failed":
                raise
        else:
            raise AssertionError("accepted changed signature or opening")
    return counters


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--window-bits", type=int, choices=(8, 16), default=16)
    cli.add_argument("--layout", nargs="+", choices=("stacks", "rings", "fused"),
                     default=("stacks", "rings", "fused"))
    cli.add_argument("--roots", nargs="+", choices=("individual", "blocks", "folded"),
                     default=("individual", "blocks", "folded"))
    cli.add_argument("--verify", action="store_true", help="sign every selected leaf and run the mutation controls")
    args = cli.parse_args()
    tables = finney.PublicTables(curve.public_key(TEST_SECRET), args.window_bits)
    print("roots layout raw_bytes 4h_bytes storage_bytes sha256_raw [dispatches hashes sha_blocks]")
    with TemporaryDirectory() as directory:
        parser = parse.build_parser(directory)
        for roots in args.roots:
            for layout in args.layout:
                code, start, payload = compile_program(tables, layout, roots)
                packed = parse.encode(code, parser)
                assert wire.decode(packed) == code
                counters = verify(tables, layout, code, start) if args.verify else ()
                print(roots, layout, len(code), len(packed), payload, sha256(code).hexdigest(),
                      *counters, flush=True)
