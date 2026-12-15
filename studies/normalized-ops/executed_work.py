"""Score signed 0xda spends under the proposed executed-work tariff."""

import argparse
import json
from pathlib import Path
from unittest.mock import patch

from corpus import signed_fixtures
import register_vm as vm


def score(fixture):
    """Replay the original spend, recording the two CHAIN terms absent from its receipt."""
    if hasattr(vm, "TICKS_PER_CU"):
        raise RuntimeError("The production VM already charges entry and prefix revisits. "
                           "Run this historical projection from revision 1540d5c5 "
                           "as described in studies/normalized-ops/README.md.")
    chain = vm.chain
    prefix_blocks = 0
    prefix_groups = 0

    def counted(prefix, state, start, end, width, size, **kwargs):
        nonlocal prefix_blocks, prefix_groups
        result = chain(prefix, state, start, end, width, size, **kwargs)
        assert kwargs["prepared_prefix"] and result.calls == end - start
        rereads = max(0, result.calls - 1)
        prefix_blocks += rereads * (sum(map(len, prefix)) // 64)
        prefix_groups += (rereads * len(prefix) + 7) // 8
        return result

    tx = fixture.tx
    assert tx.context.leaf_version == vm.DEQUE_LEAF_VERSION
    with patch.object(vm, "chain", counted):
        receipt = vm.execute_register(fixture.program, [fixture.stream], tx.control_block,
                                      sighash_context=tx.context, annex=tx.context.annex)
    assert (receipt.budget_spent, receipt.decoded_positions) == (fixture.work, fixture.dispatches)
    entry = (len(fixture.program) + 7) // 8
    ticks = entry + receipt.budget_spent + prefix_blocks + prefix_groups
    assert 86 * receipt.hash_compression_blocks <= 85 * ticks
    return dict(release_ticks=receipt.budget_spent, entry_ticks=entry,
                repeated_prefix_blocks=prefix_blocks, repeated_prefix_groups=prefix_groups,
                ticks=ticks, single_input_units=(ticks + 3) // 4,
                default_units=164 + fixture.witness_size())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stwo-batch", type=Path)
    parser.add_argument("--stwo-plain-call", type=Path)
    parser.add_argument("--stwo-diagnostic", type=Path)
    parser.add_argument("--finney-file", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    cases = signed_fixtures(args.stwo_batch, args.stwo_plain_call, args.stwo_diagnostic,
                            args.finney_file)
    results = {fixture.name: score(fixture) for fixture in cases}
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
