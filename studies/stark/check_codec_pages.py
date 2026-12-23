"""Replay measured compression lifetimes against the pinned Recursive Stwo spend."""
from argparse import ArgumentParser
import csv
from dataclasses import replace
from hashlib import sha256
from pathlib import Path

from deque_compiler import compile_program
from deque_replay import spend
from page_schedule import PagePlan, PageSchedule
from register_vm import BLOCK_COMPUTE_LIMIT, execute_register, reserve_transaction
from replay import upstream_fixture
from script_vm import witness_size


PROGRAMS = {
    "batch": "eac44d42170b5a9975f43a297a922679307c2e1af31121a9346a82bf14bf6a85",
    "plain": "81a399e8f240090da8339f56379e21cb4a385ba955b7a711358d55ad77451bac",
}


def peak(last):
    return max(sum(p <= i <= end for p, end in enumerate(last)) for i in range(len(last)))


def replay(upstream):
    profile, chunks, _ = upstream_fixture(upstream)
    proof = b"".join(chunks)
    with Path(__file__).with_name("packed-codecs.csv").open(newline="") as measurements:
        rows = list(csv.DictReader(measurements))
    for layout, digest in PROGRAMS.items():
        program, _, _ = compile_program(profile, batched=layout == "batch")
        if sha256(program).hexdigest() != digest:
            raise ValueError(f"{layout} program differs from the measured program")
        tx = spend(program)
        size = len(program)
        execution = PagePlan(size)
        raw = execute_register(program, [proof], tx.control_block, sighash_context=tx.context, plan=execution)
        for row in rows:
            if row["layout"] != layout:
                continue
            codec = row["codec"]
            history = bytes.fromhex(row["history_last_hex"])
            if any(not p <= end < len(history) for p, end in enumerate(history)):
                raise ValueError(f"invalid history for {codec}")
            combined = PagePlan(size)
            combined.expiry = [max(h, e) for h, e in zip(history, execution.expiry, strict=True)]
            tape = combined.encode()
            if (tape is None or peak(history) != int(row["history_pages"])
                    or peak(combined.expiry) != int(row["combined_pages"])):
                raise ValueError(f"page capacity mismatch for {codec}")
            schedule = PageSchedule(size, tape)
            if any(end > schedule.expiry[p] for p, end in enumerate(history)):
                raise ValueError(f"missing history for {codec}")

            # Large items include a length in the outer header. Short items
            # need a length prefix unless the codec already carries one.
            has_size = codec == "4HALF" or codec.startswith("Zstd-")
            overhead = 5 + len(tape) if tape else (1 if has_size else 4)
            item = int(row["stream_bytes"]) + overhead
            physical = witness_size([proof, bytes(item), tx.control_block])
            if item != int(row["item_bytes"]) or physical != int(row["witness_bytes"]) or size > 16 * physical:
                raise ValueError(f"size mismatch for {codec}")
            _, ticks = reserve_transaction([(physical, program)], BLOCK_COMPUTE_LIMIT)
            paid = execute_register(program, [proof], tx.control_block, sighash_context=tx.context,
                                    compute_ticks=ticks, physical_program_bytes=item,
                                    schedule=schedule if tape else None)
            if paid != replace(raw, budget_remaining=ticks - raw.budget_spent):
                raise ValueError(f"execution mismatch for {codec}")
            print(layout, codec, item, physical, peak(combined.expiry), paid.budget_spent)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("upstream", type=Path)
    replay(cli.parse_args().upstream)
