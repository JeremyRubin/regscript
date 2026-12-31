"""Verify the Stwo declared-deque leaf and its compact Zstd presentation."""
from argparse import ArgumentParser
from compression.zstd import decompress
from contextlib import closing
from hashlib import sha256
import json
from pathlib import Path

from deque_compiler import compile_program
from fips205_spend import make_p2mr_transaction
from compact_zstd import restore
from page_schedule import schedule_size
from p2mr_transport import WHOLE_LIMIT, encode_program
from register_validation import RegisterInput, verify_register_transaction
from register_vm import BLOCK_COMPUTE_LIMIT, DEQUE_LEAF_VERSION, TICKS_PER_CU, input_allowance, scan_program
from replay import upstream_fixture
from routines.release_replay import Differential, TRANSCRIPT, check_invalid, check_transcript
from script_vm import serialize_witness
from transport_replay import check_spend


def spend(program, annex=None):
    return make_p2mr_transaction(program, annex, leaf_version=DEQUE_LEAF_VERSION,
                                 sibling_hash=None, output_scriptpubkey=None)


def replay(vm, upstream, output, *, batched=True, diagnostic=None):
    profile, chunks, _ = upstream_fixture(upstream)
    if diagnostic:
        trace = json.loads(diagnostic.read_bytes())
        if (trace["diagnostic_checks"] != 31_605 or trace["hint_layout"] != profile["hint_layout"]
                or list(map(bytes.fromhex, trace["witness"])) != chunks):
            raise ValueError("upstream diagnostic does not correspond to the measured proof")
        profile = trace
    proof = b"".join(chunks)
    program, banks, cursors = compile_program(profile, batched=batched)
    if scan_program(program)[2]:
        raise ValueError("compiled verifier contains a success marker")
    tx = spend(program)
    plans = {}
    if len(program) > WHOLE_LIMIT:
        raw_entry = RegisterInput(tx.context, (proof, program, tx.control_block))
        verify_register_transaction([raw_entry], BLOCK_COMPUTE_LIMIT, plans=plans)
    item = encode_program(program, plan=plans.get(0))
    if item is None:
        raise ValueError("the pinned verifier no longer fits the page schedule")
    stream = item[1:]
    entry = RegisterInput(tx.context, (proof, item, tx.control_block))
    size, decoded, _ = entry.resolve()
    if decoded != program or decompress(restore(stream)) != program:
        raise ValueError("compact Zstd decoder did not recover the committed program")
    ticks = TICKS_PER_CU * input_allowance(size, decoded)
    result = check_transcript(vm, decoded, proof, tx, compute_ticks=ticks,
                              physical_program_bytes=len(item))
    # The transcript compares resident kernels at an exact tick balance.
    # Replay the wire item through both entry points for page and funding checks.
    accepted, _, _, native, transport = check_spend(vm, tx, item, proof, decoded=decoded)
    _, (receipt,) = verify_register_transaction([entry], BLOCK_COMPUTE_LIMIT)
    if not accepted or native != receipt or receipt != result:
        raise ValueError("the presentation changed the execution receipt")
    rejected = check_invalid(vm, profile, program, chunks, make_spend=spend)
    raw = serialize_witness([proof, program, tx.control_block])
    base = 3 * len(tx.serialize())
    report = dict(raw_weight=base + len(tx.serialize(raw)), external_weight=base + len(tx.serialize(transport)),
                  program_bytes=len(program), stream_bytes=len(stream), item_bytes=len(item),
                  banks=banks, cursor_count=cursors,
                  declared_bytes=sum((w if w <= 520 else w - 518) * n for w, n in banks),
                  program_sha256=sha256(program).hexdigest(), stream_sha256=sha256(stream).hexdigest(),
                  proof_bytes=len(proof), proof_sha256=sha256(proof).hexdigest(),
                  executed_ticks=receipt.budget_spent, schedule_bytes=schedule_size(len(program)),
                  reserved_cu=ticks // 4, physical_witness_bytes=size,
                  dispatches=result.decoded_positions,
                  hashes=result.hash_calls, sha256_blocks=result.hash_compression_blocks,
                  transcript_sha256=TRANSCRIPT, rejected=rejected)
    if diagnostic:
        report["assertions"] = profile["diagnostic_checks"]
    output.mkdir(exist_ok=True, parents=True)
    (output / "program.bin").write_bytes(program)
    (output / "program.z16").write_bytes(stream)
    (output / "spend.hex").write_text(tx.serialize(raw).hex() + "\n")
    (output / "spend.z16.hex").write_text(tx.serialize(transport).hex() + "\n")
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("upstream", type=Path)
    cli.add_argument("--library", type=Path, required=True)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--plain-calls", action="store_true", help="materialize every operand in registers")
    cli.add_argument("--diagnostic", type=Path, help="compile the upstream differential-reference profile")
    args = cli.parse_args()
    with closing(Differential(args.library, False, False)) as vm:
        result = replay(vm, args.upstream, args.out,
                        batched=not args.plain_calls, diagnostic=args.diagnostic)
        print(json.dumps(result, indent=2))
