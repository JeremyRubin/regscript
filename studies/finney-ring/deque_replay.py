"""Sign the Finney comparison programs for the declared-deque leaf and replay them."""
from argparse import ArgumentParser
from contextlib import closing, nullcontext
from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from compare import ROOT, TEST_SECRET, compile_program, curve, finney, parse
from fips205_spend import make_p2mr_transaction
from p2mr_transport import FOUR_H_P2, WHOLE_LIMIT, execution_schedule, relay_programs
from register_deque import deque_program
from register_validation import RegisterInput, verify_register_transaction
from register_vm import BLOCK_COMPUTE_LIMIT, DEQUE_LEAF_VERSION, execute_register, reserve_transaction
from script_vm import ScriptFailure, serialize_witness, witness_size


def compile_deque(tables, layout, roots, contribution=None):
    prototype, start, _ = compile_program(tables, layout, roots)
    if layout == "stacks":
        # A 96-byte shift register is also live across the column arithmetic
        # in the two forms sharing a root commitment register.
        banks = [(8, 24), (520 + 48, 39) if roots == "individual" else (520 + 96, 40)]
    else:
        banks = [(8, 6), (8, 25), (8, 6), (8, 6), (48, 3)]
        if roots != "individual":
            banks.append((96, 1))
    arena = sum((width if width <= 520 else width - 518) * capacity for width, capacity in banks)
    return deque_program(banks, prototype[start:], contribution=contribution), arena


def replay(tables, layout, roots, parser, execute=execute_register, *, contribution=None, output=None):
    program, arena = compile_deque(tables, layout, roots, contribution)
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION, output_scriptpubkey=None)
    digest = tx.context.digest(program, 0xffffffff)
    signature = curve.sign(TEST_SECRET, digest)
    if not curve.verify(tables.public, digest, signature):
        raise ValueError("invalid reference signature")
    proof = finney.witness_stream(tables, digest, signature)

    def run(item, candidate):
        entry = RegisterInput(tx.context, (candidate, item, tx.control_block))
        size, decoded = entry.resolve()
        _, ticks = reserve_transaction([(size, decoded)], BLOCK_COMPUTE_LIMIT)
        result = execute(decoded, [candidate], tx.control_block, sighash_context=tx.context,
                         compute_ticks=ticks, physical_program_bytes=len(item),
                         schedule=execution_schedule(item, decoded))
        return result, ticks

    def funded(items):
        try:
            run(items[0], proof)
        except ScriptFailure as failure:
            if str(failure) != "register work budget exhausted":
                raise
            return False
        return True

    plans = {}
    if len(program) > WHOLE_LIMIT:
        entry = RegisterInput(tx.context, (proof, program, tx.control_block))
        verify_register_transaction((entry,), BLOCK_COMPUTE_LIMIT, plans=plans)
    item, = relay_programs([program], lambda _, item: witness_size([proof, item, tx.control_block]),
                           funded, parser, plans=plans)
    result, ticks = run(item, proof)
    first = 2 * curve.WIDTH + 1 + 4 * curve.WIDTH + 8 * 32 + 2 * curve.WIDTH
    step = 4 * curve.WIDTH + tables.bits * 32 + curve.WIDTH + 3 * (curve.WIDTH + 1)
    for offset in (2 * curve.WIDTH - 1, first, first + step * (len(tables.windows) - 1)):
        bad = bytearray(proof)
        bad[offset] ^= 1
        try:
            run(item, bytes(bad))
        except ScriptFailure as failure:
            if str(failure) != "register equality failed":
                raise
        else:
            raise AssertionError("accepted edited Finney scalar or Merkle sibling")
    witness = serialize_witness([proof, item, tx.control_block])
    if output is not None:
        output.write_bytes(tx.serialize(witness))
    codec = "raw" if item == program else "4hp2" if item[:1] == FOUR_H_P2 else "4h"
    return (len(program), codec, len(item), len(witness),
            ticks // 4, result.budget_spent, arena, result.decoded_positions,
            result.hash_calls, result.hash_compression_blocks, sha256(witness).hexdigest())


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--window-bits", type=int, choices=(8, 16), default=16)
    cli.add_argument("--library", type=Path, help="also replay on the native interpreter")
    cli.add_argument("--roots", choices=("individual", "blocks", "folded"))
    cli.add_argument("--layout", choices=("stacks", "rings", "fused"))
    cli.add_argument("--contribution", type=int, help="commit this many CU before signing")
    cli.add_argument("--out", type=Path, help="write one serialized transaction")
    args = cli.parse_args()
    if args.out and not (args.roots and args.layout):
        cli.error("--out requires one --roots and --layout")
    tables = finney.PublicTables(curve.public_key(TEST_SECRET), args.window_bits)
    sys.path.insert(0, str(ROOT / "interpreter"))
    from conformance import Differential
    native = closing(Differential(args.library, True, False)) if args.library else nullcontext()
    with TemporaryDirectory() as temp, native as vm:
        parser = parse.build_parser(temp)
        print("roots layout decoded transport item witness reserved_CU ticks arena dispatches hashes blocks witness_sha256")
        for roots in ([args.roots] if args.roots else ("individual", "blocks", "folded")):
            for layout in ([args.layout] if args.layout else ("stacks", "rings", "fused")):
                print(roots, layout, *replay(tables, layout, roots, parser,
                      vm.execute if vm else execute_register, contribution=args.contribution, output=args.out), flush=True)
