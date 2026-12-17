"""Compare page sizes and schedule encodings on the plain-call Stwo replay."""
from argparse import ArgumentParser
from collections import Counter
from itertools import accumulate
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from deque_replay import spend
from replay import upstream_fixture
import page_schedule as pages
from p2mr_transport import encode_program, parse, wire
from register_deque import uint
from register_validation import RegisterInput, verify_register_transaction
import register_vm as vm


def measure(upstream, program, parser):
    _, chunks, _ = upstream_fixture(upstream)
    proof = b"".join(chunks)
    tx = spend(program)
    plan = pages.PagePlan(len(program))
    vm.execute_register(program, [proof], tx.control_block, sighash_context=tx.context, plan=plan)
    item = encode_program(program, parser, plan=plan)
    if item is None or len(program) <= pages.PAGE_BYTES * pages.SLOTS:
        raise ValueError("expected a schedulable plain-call replay")
    entry = RegisterInput(tx.context, (proof, item, tx.control_block))
    _, (receipt,) = verify_register_transaction([entry], vm.BLOCK_COMPUTE_LIMIT)
    tape = pages.schedule_size(len(program))
    inner = item[4 + tape:]
    print("program", len(program), "tagged stream", len(inner), "choices", tape,
          "4HALF-P2", len(item), "ticks", receipt.budget_spent)

    # The historical F16 candidate stored a 4-byte header and one uint16 per frame.
    frames = (program[i:i + 16384] for i in range(0, len(program), 16384))
    print("F16", 4 + sum(2 + min(len(f), 1 + len(parse.encode(f, parser))) for f in frames))
    relative = b"".join(uint(e - i) for i, e in enumerate(plan.expiry))
    deltas = (e - prev for e, prev in zip(plan.expiry, [0] + plan.expiry))
    zigzag = b"".join(uint(2 * d if d >= 0 else -2 * d - 1) for d in deltas)
    print("relative", len(relative), "differential", len(zigzag),
          "tagged differential", 1 + len(parse.encode(zigzag, parser)))

    # Group fine-grained VM and match reads into each experimental page size.
    unit = 64
    with patch.object(vm, "PAGE_BYTES", unit), patch.object(pages, "PAGE_BYTES", unit):
        fine = pages.PagePlan(len(program))
        vm.execute_register(program, [proof], tx.control_block, sighash_context=tx.context, plan=fine)
        if wire.decode(inner[1:], check_match=fine.check_match) != program:
            raise ValueError("program mismatch")
    print("page bytes, pages, peak live bytes, FIFO bytes, schedule bytes, duplicate pages")
    for width in (512, 1024, 2048, 4096, 8192, 16384):
        group = width // unit
        ends = [max(fine.expiry[i:i + group]) // group for i in range(0, len(fine.expiry), group)]
        released = Counter(ends)
        peak = max(accumulate(1 - released[i - 1] for i in range(len(ends))))
        fifo = max(e - i + 1 for i, e in enumerate(ends))
        slots = 131072 // width
        size = (max(0, len(ends) - slots) * (slots.bit_length() - 1) + 7) // 8
        unique = {program[i:i + width] for i in range(0, len(program), width)}
        print(width, len(ends), peak * width, fifo * width, size if peak <= slots else "overflow",
              len(ends) - len(unique))
        if width == pages.PAGE_BYTES:
            if ends != plan.expiry or size != tape:
                raise ValueError("grouped reads disagree with the reference schedule")
            # Each unit can leave once all earlier units in its page can leave.
            drops = Counter()
            for i in range(0, len(fine.expiry), group):
                drops.update(e // group for e in accumulate(fine.expiry[i:i + group], max))
            print("ideal prefix peak bytes", max(accumulate(width - unit * drops[i - 1]
                                                            for i in range(len(ends)))))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("upstream", type=Path)
    cli.add_argument("program", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as directory:
        measure(args.upstream, args.program.read_bytes(), parse.build_parser(directory))
