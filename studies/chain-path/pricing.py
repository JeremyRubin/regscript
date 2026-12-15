"""Reprice the hash kernels on the published CHAIN and PATH corpus."""

import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def groups(parts):
    return (parts + 7) // 8


def blocks(length):
    return (length + 72) // 64


def compare(shapes, receipt):
    """All columns retain setup, dispatch, operand costs and every other opcode."""
    repeated = 0
    # The receipt records the per-call rounding that the CSV aggregates omit.
    observed = receipt["repeated_prefix_groups"]
    flat = immediate = known_prefix = prepared = short = 0
    parent_rate_extra = 0
    for row in shapes:
        op = row["op"]
        if op == "none":
            continue
        length, parts, w, n, limit, leaf, calls, hashes, saved = (
            int(row[field]) for field in ("prefix_bytes", "segments", "counter_bytes",
                                          "digest_bytes", "end_or_depth", "hash_leaf",
                                          "invocations", "sha_calls", "reusable_blocks"))
        full = length // 64
        short += 3 * hashes
        if op == "CHAIN":
            assert not leaf and parts <= 62 and length + w + n <= 1024
            assert parts <= 8 and length + w + n <= 119
            observed += hashes * blocks(length + w + n)
            repeated += saved
            flat += calls * (255 * blocks(1024) + groups(254 * 62))
            visits = groups(max(limit - 1, 0) * parts)
            cap = min(1024, 520 * parts + w + n)
            immediate += calls * (limit * blocks(cap) + visits)
            known_prefix += calls * (limit * blocks(length + w + n) + visits)
            # Each active lane prepares its full prefix once. Across the
            # row, hashes * full - saved equals active lanes * full, even
            # with zero-round lanes. A round has at most two tail blocks.
            assert saved <= hashes * full
            if full:
                active = hashes - saved // full
                assert saved % full == 0 and 0 <= active <= min(calls, hashes)
            prepared += hashes * full - saved + 2 * hashes
        elif op == "PATH":
            assert parts == 1 and hashes == calls * (limit + leaf)
            assert length + 2 * w + 2 * n <= 119

            def path(prefix):
                parent = blocks(prefix + 2 * w + 2 * n) + 1
                initial = blocks(prefix + 2 * w + n) + 1
                return calls * (limit * parent + leaf * initial)

            exact = path(length)
            parent_rate_extra += calls * leaf * (blocks(length + 2 * w + 2 * n)
                                                 - blocks(length + 2 * w + n))
            observed += exact
            flat += calls * 128 * (blocks(520 + 2 * 8 + 2 * 32) + 1)
            immediate += path(520)
            known_prefix += exact
            prepared += (calls * full if hashes else 0) + path(63)
        else:
            raise ValueError(f"unrecognized addressed instruction {op}")

    assert repeated == receipt["repeated_prefix_blocks"]
    ticks = receipt["entry_ticks"] + receipt["release_ticks"] + repeated + receipt["repeated_prefix_groups"]
    assert ticks == receipt["ticks"]
    common = ticks - observed
    assert common >= 0
    columns = (observed, flat, immediate, known_prefix, prepared, short)
    return tuple((common + core + 3) // 4 for core in columns) + (parent_rate_extra,)


def main():
    receipts = json.loads((HERE.parent / "normalized-ops/executed-work.json").read_text())
    shapes = {}
    with (HERE / "corpus-usage.csv").open() as data:
        for row in csv.DictReader(data):
            shapes.setdefault(row["fixture"], []).append(row)
    print("fixture,proposed_cu,flat_core_cu,immediate_bound_cu,known_prefix_max_rounds_cu,"
          "prepared_tail_bound_cu,short_three_ticks_cu,path_parent_rate_extra_ticks")
    for name, rows in shapes.items():
        costs = compare(rows, receipts[name])
        assert costs[0] == receipts[name]["single_input_units"]
        print(name, *costs, sep=",")


if __name__ == "__main__":
    main()
