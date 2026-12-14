"""Sign the Finney comparison programs for the declared-deque leaf and replay them."""
from argparse import ArgumentParser
from contextlib import closing, nullcontext
from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from compare import ROOT, TEST_SECRET, compile_program, curve, finney, parse, wire
from fips205_spend import make_p2mr_transaction
from register_deque import deque_program
from register_vm import DEQUE_LEAF_VERSION, execute_register, register_work_budget
from script_vm import ScriptFailure, witness_size


def compile_deque(tables, layout, roots):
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
    return deque_program(banks, prototype[start:]), arena


def replay(tables, layout, roots, parser, execute=execute_register):
    program, arena = compile_deque(tables, layout, roots)
    packed = parse.encode(program, parser)
    if wire.decode(packed) != program:
        raise ValueError("Finney 4h round trip failed")
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION, output_scriptpubkey=None)
    digest = tx.context.digest(program, 0xffffffff)
    signature = curve.sign(TEST_SECRET, digest)
    if not curve.verify(tables.public, digest, signature):
        raise ValueError("invalid reference signature")
    proof = finney.witness_stream(tables, digest, signature)

    def run(candidate):
        return execute(program, [candidate], tx.control_block, sighash_context=tx.context)

    result = run(proof)
    first = 2 * curve.WIDTH + 1 + 4 * curve.WIDTH + 8 * 32 + 2 * curve.WIDTH
    step = 4 * curve.WIDTH + tables.bits * 32 + curve.WIDTH + 3 * (curve.WIDTH + 1)
    for offset in (2 * curve.WIDTH - 1, first, first + step * (len(tables.windows) - 1)):
        bad = bytearray(proof)
        bad[offset] ^= 1
        try:
            run(bytes(bad))
        except ScriptFailure as failure:
            if str(failure) != "register equality failed":
                raise
        else:
            raise AssertionError("accepted edited Finney scalar or Merkle sibling")
    budget = register_work_budget(witness_size([proof, b"\x04" + packed, tx.control_block]))
    return (len(program), len(packed), arena, result.decoded_positions, result.budget_spent,
            result.hash_calls, result.hash_compression_blocks, budget, sha256(program).hexdigest())


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--window-bits", type=int, choices=(8, 16), default=16)
    cli.add_argument("--library", type=Path, help="also replay on the native interpreter")
    args = cli.parse_args()
    tables = finney.PublicTables(curve.public_key(TEST_SECRET), args.window_bits)
    sys.path.insert(0, str(ROOT / "interpreter"))
    from conformance import Differential
    native = closing(Differential(args.library, True, False)) if args.library else nullcontext()
    with TemporaryDirectory() as temp, native as vm:
        parser = parse.build_parser(temp)
        print("roots layout raw 4h arena dispatches work hashes blocks compact_budget sha256")
        for roots in ("individual", "blocks", "folded"):
            for layout in ("stacks", "rings", "fused"):
                print(roots, layout, *replay(tables, layout, roots, parser,
                      vm.execute if vm else execute_register), flush=True)
