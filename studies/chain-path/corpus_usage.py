"""Count executed addressed hashes in authenticated 0xda application fixtures."""

import argparse
import csv
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "studies/normalized-ops"))
from corpus import signed_fixtures
import register_vm as vm


def rows(fixture):
    shapes = {}
    chain, path = vm.chain, vm.merkle_path

    def observe(op, prefix, width, n, limit, leaf, hashes):
        data = b"".join(prefix)
        key = op, len(data), len(prefix), width, n, limit, leaf
        calls, rounds, saved = shapes.get(key, (0, 0, 0))
        saved += max(0, hashes - 1) * (len(data) // 64)
        shapes[key] = calls + 1, rounds + hashes, saved

    def counted_chain(prefix, state, start, end, width, n, **kwargs):
        result = chain(prefix, state, start, end, width, n, **kwargs)
        observe("CHAIN", prefix, width, n, end, 0, result.calls)
        return result

    def counted_path(prefix, index, node, siblings, width, n, **kwargs):
        result = path(prefix, index, node, siblings, width, n, **kwargs)
        observe("PATH", prefix, width, n, len(siblings), int(kwargs["hash_leaf"]), result.calls)
        return result

    with patch.object(vm, "chain", counted_chain), patch.object(vm, "merkle_path", counted_path):
        receipt = vm.execute_register(fixture.program, [fixture.stream], fixture.tx.control_block,
                                      sighash_context=fixture.tx.context, annex=fixture.tx.context.annex)
    assert (receipt.budget_spent, receipt.decoded_positions) == (fixture.work, fixture.dispatches)
    if not shapes:
        yield fixture.name, "none", 0, 0, 0, 0, 0, 0, 0, 0, 0
    for key, counts in sorted(shapes.items()):
        yield fixture.name, *key, *counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stwo-batch", type=Path)
    parser.add_argument("--stwo-plain-call", type=Path)
    parser.add_argument("--stwo-diagnostic", type=Path)
    parser.add_argument("--finney-file", type=Path)
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("fixture", "op", "prefix_bytes", "segments", "counter_bytes", "digest_bytes",
                     "end_or_depth", "hash_leaf", "invocations", "sha_calls", "reusable_blocks"))
    for fixture in signed_fixtures(args.stwo_batch, args.stwo_plain_call, args.stwo_diagnostic, args.finney_file):
        writer.writerows(rows(fixture))
