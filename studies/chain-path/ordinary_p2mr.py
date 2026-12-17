"""Sign and measure current P2MR controls with ordinary hash loops."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "demo"), str(ROOT)]

import compact_wots as wots
from corpus_ablation import wots_plain
from current import compile_program
from fips205_adapter import generate_keypair, sign, verify
from fips205_spend import make_p2mr_transaction
from p2mr_transport import encode_program
from register_deque import uint
from register_stream import witness_stream
from register_validation import RegisterInput, verify_register_transaction
from register_vm import BLOCK_COMPUTE_LIMIT, DEQUE_LEAF_VERSION, _Reader
from script_vm import ScriptFailure, witness_size
from studies.stark.ladder.parse import build_parser


def measure(program, tx, stream, parser):
    items = (stream, program, tx.control_block)
    _, (receipt,) = verify_register_transaction([RegisterInput(tx.context, items)], BLOCK_COMPUTE_LIMIT)
    changed = stream[:-1] + bytes([stream[-1] ^ 1])
    try:
        verify_register_transaction([RegisterInput(tx.context, (changed, *items[1:]))], BLOCK_COMPUTE_LIMIT)
    except ScriptFailure:
        pass
    else:
        raise AssertionError("accepted a changed proof")
    tagged = encode_program(program, parser)
    return dict(program=len(program), raw_witness=witness_size(items),
                tagged_witness=witness_size((stream, tagged, tx.control_block)), ticks=receipt.budget_spent)


def controls(parser):
    private, public = generate_keypair()
    program = compile_program(public, lower_chain=True, lower_path=True)
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
    digest = tx.context.digest(program, 0xffffffff)
    signature = sign(private, digest)
    assert verify(public, digest, signature)
    yield "fips", measure(program, tx, witness_stream(public, signature), parser)

    for profile in (4, 8):
        key = wots.CompactKey(profile)
        program = wots_plain(profile, wots.deque_verifier(profile, key.commitment))
        if profile == 8:
            reader = _Reader(program, 1, len(program))
            assert program[0] & 128 and reader.routine_uint() == 695
            program = program[:1] + uint(5000) + program[reader.pos:]
        tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
        digest = tx.context.digest(program, 0xffffffff)
        signature = key.sign_once(digest)
        assert wots.verify(profile, key.public_seed, key.commitment, digest, signature)
        stream = wots.witness_stream(profile, key.public_seed, signature)
        yield f"wots-{profile:02x}", measure(program, tx, stream, parser)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json.dumps(dict(controls(build_parser(directory))), indent=2))
