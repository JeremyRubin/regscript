"""Compare ordinary SHA-256 against CHAIN in compact WOTS and PATH in Finney-384."""

import argparse
from dataclasses import replace
import json
from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "studies/normalized-ops"))
sys.path.insert(0, str(ROOT / "studies/stark"))
from fixture import application_fixture, finney_fixture
from executed_work import score
from packing import Encoders
import compact_wots as wots
import register_vm as vm
from fips205_spend import make_p2mr_transaction
from register_deque import BankOp, Routine, bank_op, call_routine, deque_program
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, ITERATION, byte, emit, static_repeat, zeros
from register_policy import PolicyOp as P
from register_vm import Op, hash_widths, policy_const, policy_if, policy_op
from script_vm import ScriptFailure, serialize_witness


def wots_plain(profile, original):
    params = wots.PROFILES[profile]
    end = (1 << params.digit_bits) - 1
    digits, prefix, digit, state, lane_prefix, skip = 3, 5, 6, 7, 8, 9
    def get_digit(width):
        return emit(Op.SLICE, digit, BYTE_UNITS | INDEX_BY_ITERATION | digits, 0, 1, width)

    read = emit(Op.READ, state, wots.N)
    native = static_repeat(params.lanes, get_digit(1), read,
                           emit(Op.CHAIN, vm.STACK_DEST, state, digit, end, hash_widths(1, wots.N),
                                2, prefix, ITERATION))
    # The outer ordinal belongs to the chain address. Capture it before the
    # inner REPEAT gives ITERATION the candidate step number.
    advance = emit(Op.HASH, state, wots.N, 3, lane_prefix, ITERATION, state)
    ordinary = static_repeat(params.lanes, get_digit(8), read, emit(Op.JOIN, lane_prefix, 2, prefix, ITERATION),
                             static_repeat(end, policy_op(P.LT, skip, ITERATION, digit), policy_if(skip, b"", advance)),
                             bank_op(BankOp.PUSH, 0, state))
    assert original.count(native) == 1 and original == wots.deque_verifier(profile, original[-32:])
    return original.replace(native, ordinary)


def path_routine(depth, table_heights):
    width = depth // 8
    # The fused blocks compiler writes new r4/r5 coordinates after the root
    # check. Its chord's first _canonical writes r9/r10 before it reads either.
    # The offset opening uses the same ABI and r8 still holds both scalars.
    sibling, height, index, node, heights, left = 4, 5, 6, 7, 9, 10
    if table_heights:
        bits = depth.bit_length()
        values = sum(i << ((depth - i) * bits) for i in range(1, depth + 1))
        setup = policy_const(heights, values.to_bytes(depth * bits // 8, "big"))
        next_height = emit(Op.SLICE, height, INDEX_BY_ITERATION | heights, 0, bits, width)
    else:
        setup = b""
        next_height = (policy_op(P.ADD, height, ITERATION, byte(1))
                       + emit(Op.SLICE, height, BYTE_UNITS | height, 8 - width, width, width))
    level = b"".join((
        emit(Op.SLICE, left, index, depth - 1, 1, 1), policy_op(P.NOT, left, left),
        emit(Op.SLICE, index, index, 0, depth - 1, width),
        emit(Op.READ, sibling, 32), next_height,
        policy_if(left, emit(Op.HASH, node, 32, 4, height, index, node, sibling),
                  emit(Op.HASH, node, 32, 4, height, index, sibling, node))))
    return setup + static_repeat(depth, level)


def finney_plain(fixture, table_heights=True):
    code = fixture.program
    reader = vm._Reader(code, 0, len(code))
    banks = [(reader.routine_uint(), reader.routine_uint()) for _ in range(reader.routine_uint())]
    assert reader.routine_uint() == 0
    start = reader.pos
    # Capture verified instruction boundaries from the signed release program.
    # Both Finney opening templates occur at the top level of main.
    sites = {}
    index_hash = vm._DequeMachine.index_hash
    def trace(machine, op, source, iteration):
        depth = source.data[source.pos + 2]
        assert op == Op.PATH and iteration is None and depth in (8, 16)
        assert len(machine.registers[6]) == depth // 8
        sites[source.pos - 1] = depth
        return index_hash(machine, op, source, iteration)

    with patch.object(vm._DequeMachine, "index_hash", trace):
        vm.execute_register(code, [fixture.stream], fixture.tx.control_block, sighash_context=fixture.tx.context)
    chunks = []
    for pos, depth in sorted(sites.items()):
        instruction = emit(Op.PATH, 7, zeros(0), 6, depth, hash_widths(depth // 8, 32), 7)
        assert code[pos:pos + len(instruction)] == instruction
        chunks.extend((code[start:pos], call_routine(0 if depth == 8 else 1)))
        start = pos + len(instruction)
    assert list(sites.values()).count(8) == 1 and list(sites.values()).count(16) == 48
    chunks.append(code[start:])
    routines = [path_routine(depth, table_heights) for depth in (8, 16)]
    return deque_program(banks, b"".join(chunks), routines=map(Routine, routines))


def measure(fixture, program, encoders, message):
    # The same generous annex and published signature isolate ISA costs. The
    # benchmark host supplies its original TapSighash for both programs.
    annex = b"\x50" + bytes(32767)
    tx = make_p2mr_transaction(program, annex, leaf_version=vm.DEQUE_LEAF_VERSION)
    stream = fixture.stream
    def run(data):
        return vm.execute_register(program, [data], tx.control_block, sighash_context=tx.context, annex=annex)
    with patch.object(vm.RegisterAuth, "digest", return_value=message):
        result = run(stream)
        proposed = score(replace(fixture, program=program, tx=tx, work=result.budget_spent,
                                 dispatches=result.decoded_positions, item_bytes=len(program)))
        if fixture.name == "finney":
            first = 2 * 48 + 1 + 4 * 48 + 8 * 32 + 2 * 48
            stride = 4 * 48 + 16 * 32 + 48 + 3 * 49
            offsets = (2 * 48 - 1, first, first + 47 * stride)
        else:
            offsets = (len(stream) - 1,)
        for at in offsets:
            bad = bytearray(stream)
            bad[at] ^= 1
            try:
                run(bytes(bad))
            except ScriptFailure as failure:
                assert str(failure) == "register equality failed"
            else:
                raise AssertionError("accepted altered authentication data")
    wire = encoders.sizes(program)
    target = vm.register_witness_for_work(result.budget_spent)
    raw_annex = wots.funding_annex([stream, program, tx.control_block], target)
    shortest = bytes(min(wire.values()))
    shortest_witness = len(serialize_witness([stream, shortest, tx.control_block]))
    shortest_annex = wots.funding_annex([stream, shortest, tx.control_block], target)
    fields = [program.hex(), stream.hex(), tx.control_block.hex(), annex.hex(), message.hex(),
              str(tx.context.version), str(tx.context.lock_time),
              str(int.from_bytes(tx.context.input_sequence, "little")), "normal", str(result.budget_remaining)]
    return (dict(program_item_bytes=wire, dispatches=result.decoded_positions,
                 release_work=result.budget_spent, raw_minimum_annex_bytes=len(raw_annex or b""),
                 smallest_unpadded_witness_bytes=shortest_witness,
                 smallest_transport_minimum_annex_bytes=len(shortest_annex or b""),
                 proposed_ticks=proposed["ticks"], single_input_units=proposed["single_input_units"],
                 calls=result.hash_calls, blocks=result.hash_compression_blocks),
            "\n".join(fields) + "\n")


def fresh_wots(profile, row):
    """Independently sign the generic program's actual commitment with a disposable key."""
    key = wots.CompactKey(profile)
    program = wots_plain(profile, wots.deque_verifier(profile, key.commitment))
    length = row["raw_minimum_annex_bytes"]
    annex = b"\x50" + bytes(length - 1) if length else None
    tx = make_p2mr_transaction(program, annex, leaf_version=vm.DEQUE_LEAF_VERSION)
    digest = tx.context.digest(program, 0xffffffff)
    signature = key.sign_once(digest)
    assert wots.verify(profile, key.public_seed, key.commitment, digest, signature)
    stream = wots.witness_stream(profile, key.public_seed, signature)
    checked = vm.execute_register(program, [stream], tx.control_block, sighash_context=tx.context, annex=annex)
    assert (checked.budget_spent, checked.hash_calls) == (row["release_work"], row["calls"])
    witness = [stream, program, tx.control_block] + ([annex] if annex else [])
    return len(serialize_witness(witness))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("native", type=Path, help="current interpreter regscript_bench executable")
    cli.add_argument("--finney-file", type=Path, help="cached signed 16-bit-fused Finney fixture")
    args = cli.parse_args()
    cases = []
    for profile in (4, 8, 14):
        fixture = application_fixture(ROOT / f"demo/vectors/deque/wots-{profile:02x}.json")
        cases.append((fixture, wots_plain(profile, fixture.program), 64))
    if args.finney_file:
        fixture = finney_fixture(args.finney_file)
        cases.append((fixture, finney_plain(fixture), 8))
    report = {}
    with TemporaryDirectory() as tmp:
        encoders = Encoders(Path(tmp))
        for fixture, plain, repeats in cases:
            message = fixture.tx.context.digest(fixture.program, 0xffffffff)
            rows = {name: measure(fixture, program, encoders, message) for name, program in
                    (("native", fixture.program), ("ordinary", plain))}
            assert rows["native"][0]["calls"] == rows["ordinary"][0]["calls"]
            assert rows["native"][0]["blocks"] == rows["ordinary"][0]["blocks"]
            if fixture.name in {"wots-04", "wots-08"}:
                ordinary = rows["ordinary"][0]
                ordinary["freshly_signed_raw_witness_bytes"] = fresh_wots(int(fixture.name[-2:], 16), ordinary)
            samples = {name: [] for name in rows}
            for trial in range(8):
                for name in (reversed(rows) if trial % 2 else rows):
                    elapsed = subprocess.check_output([args.native, str(repeats)], input=rows[name][1], text=True)
                    samples[name].append(int(elapsed))
            report[fixture.name] = {name: dict(**row, replays_per_sample=repeats,
                                        batch_wall_ns=samples[name], median_us=median(samples[name])/repeats/1000)
                                    for name, (row, _) in rows.items()}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
