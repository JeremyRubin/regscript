"""Measure two lower-dispatch WOTS-08 chain encodings on the release VM."""

from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
from subprocess import check_output
from tempfile import TemporaryDirectory

from corpus_ablation import ROOT, measure, wots_plain
import compact_wots as wots
from fips205_spend import make_p2mr_transaction
from fixture import application_fixture
from packing import Encoders
from register_deque import BankOp, Routine, bank_op, bank_source, call_routine, deque_program
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, ITERATION, byte, emit, static_repeat
import register_vm as vm
from register_vm import Op, PolicyOp as P, hash_widths, policy_const, policy_if, policy_op


def compile_wots(original, strategy, *, control=False):
    digits, prefix, digit, state, addr, test, seed_tail, table = 3, 5, 6, 7, 8, 9, 10, 11
    banks = [(16, 16)]
    routines = []
    setup = b""
    read_digit = emit(Op.SLICE, digit, BYTE_UNITS | INDEX_BY_ITERATION | digits, 0, 1, 1)
    read_state = emit(Op.READ, state, 16)
    native = static_repeat(16, read_digit, read_state,
                           emit(Op.CHAIN, vm.STACK_DEST, state, digit, 255, hash_widths(1, 16),
                                2, prefix, ITERATION))
    if strategy == "word":
        # The address word is seed[-6:] || lane || round. Incrementing it
        # preserves the seed and lane throughout the permitted round range.
        setup = (emit(Op.SLICE, seed_tail, BYTE_UNITS | prefix, 12, 6, 6)
                 + emit(Op.SLICE, prefix, BYTE_UNITS | prefix, 0, 12, 12))
        body = emit(Op.JOIN, addr, 3, seed_tail, ITERATION, digit)
        step = (emit(Op.HASH, state, 16, 3, prefix, addr, state)
                + policy_op(P.ADD, addr, addr, byte(1)))
        for bit in range(8):
            count = 128 >> bit
            # The zero bits of the opening digit sum to 255 - digit.
            body += (emit(Op.SLICE, test, digit, bit, 1, 1) + policy_op(P.NOT, test, test)
                     + policy_if(test, static_repeat(count, step) if count > 1 else step))
    elif strategy == "slabs":
        high, low = 12, 13
        body = (emit(Op.JOIN, addr, 2, prefix, ITERATION)
                + emit(Op.SLICE, high, digit, 0, 3, 8) + emit(Op.SLICE, low, digit, 3, 5, 8))
        for slab in range(8):
            count = 31 if slab == 7 else 32
            if slab:
                banks.append((1, count))
                counter = emit(Op.SLICE, test, BYTE_UNITS | INDEX_BY_ITERATION | table, 0, 1, 1)
                setup += (policy_const(table, bytes(range(32 * slab, 32 * slab + count)))
                          + static_repeat(count, counter, bank_op(BankOp.PUSH, slab, test)))
            source = bank_source(slab, 7) if slab else ITERATION
            step = emit(Op.HASH, state, 16, 3, addr, source, state)
            partial = static_repeat(count, policy_op(P.LT, test, ITERATION, low), policy_if(test, b"", step))
            other = b""
            if slab:
                other = (policy_op(P.LT, test, high, byte(slab))
                         + policy_if(test, static_repeat(count, step)))
            body += policy_op(P.NUMEQUAL, test, high, byte(slab)) + policy_if(test, partial, other)
        # A CALL keeps the lane REPEAT body within its one-byte length field.
        routines.append(body)
        body = call_routine(0)
    else:
        raise ValueError("unknown WOTS encoding")
    if control:
        # Supply one digit and check the endpoint independently of the signature.
        main = (emit(Op.READ, prefix, 18) + emit(Op.READ, digit, 1) + read_state + setup
                + static_repeat(1, body) + emit(Op.READ, 0, 16) + emit(Op.VERIFY_EQUAL, state, 0))
    else:
        assert original[:4] == deque_program([(16, 16)], b"")
        main = original[4:]
        assert main.count(native) == 1
        main = main.replace(native, setup + static_repeat(16, read_digit, read_state, body,
                                                         bank_op(BankOp.PUSH, 0, state)))
    return deque_program(banks, main, routines=map(Routine, routines))


def check_digits(strategy):
    code = compile_wots(None, strategy, control=True)
    annex = b"\x50" + bytes(4095)
    tx = make_p2mr_transaction(code, annex, leaf_version=vm.DEQUE_LEAF_VERSION)
    prefix = b"\x00\x08" + bytes(range(16))
    opening = bytes(reversed(range(16)))
    for digit in range(256):
        endpoint = opening
        for step in range(digit, 255):
            endpoint = sha256(prefix + bytes([0, step]) + endpoint).digest()[:16]
        stream = prefix + bytes([digit]) + opening + endpoint
        result = vm.execute_register(code, [stream], tx.control_block,
                                     sighash_context=tx.context, annex=annex)
        assert result.hash_calls == 255 - digit


def check_commitment(strategy):
    key = wots.CompactKey(8)
    program = compile_wots(wots.deque_verifier(8, key.commitment), strategy)
    annex = b"\x50" + bytes(4095)
    tx = make_p2mr_transaction(program, annex, leaf_version=vm.DEQUE_LEAF_VERSION)
    digest = tx.context.digest(program, 0xffffffff)
    signature = key.sign_once(digest)
    assert wots.verify(8, key.public_seed, key.commitment, digest, signature)
    stream = wots.witness_stream(8, key.public_seed, signature)
    receipt = vm.execute_register(program, [stream], tx.control_block, sighash_context=tx.context, annex=annex)
    assert receipt.hash_calls == 2042


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path)
    parser.add_argument("--iterations", type=int, default=128)
    parser.add_argument("--batches", type=int, default=12)
    args = parser.parse_args()
    fixture = application_fixture(ROOT / "demo/vectors/deque/wots-08.json")
    programs = {"native": fixture.program, "guard": wots_plain(8, fixture.program)}
    for name in ("word", "slabs"):
        check_digits(name)
        check_commitment(name)
        programs[name] = compile_wots(fixture.program, name)
    message = fixture.tx.context.digest(fixture.program, 0xffffffff)
    with TemporaryDirectory() as temp:
        encoders = Encoders(Path(temp))
        rows = {name: measure(fixture, program, encoders, message) for name, program in programs.items()}
    samples = {name: [] for name in rows}
    names = list(rows)
    for batch in range(args.batches):
        offset = batch % len(names)
        order = names[offset:] + names[:offset]
        for name in reversed(order) if batch // len(names) % 2 else order:
            elapsed = check_output([args.native, str(args.iterations)], input=rows[name][1], text=True)
            samples[name].append(int(elapsed))
    print(json.dumps({name: dict(**row, replays_per_sample=args.iterations, batch_wall_ns=samples[name],
                                 median_us=median(samples[name]) / args.iterations / 1000)
                      for name, (row, _) in rows.items()}, indent=2))


if __name__ == "__main__":
    main()
