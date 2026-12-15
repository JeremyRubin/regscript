"""Time ordinary signed 0xda spends with the native release verifier."""

import argparse
import json
import platform
from pathlib import Path
from statistics import median
import subprocess

from corpus import signed_fixtures
from curves.run import deque_spend
from executed_work import score
from fixture import Fixture
from register_vm import DEQUE_LEAF_VERSION, execute_register, register_work_budget
from script_vm import witness_size


# Give the short named-curve checks enough calls to time a millisecond
# scale batch. Every replay verifies one ordinary, separately funded spend.
PROFILES = {
    "named-secp256k1": 512, "default-p521": 64, "named-p521": 64,
    "explicit-secp256k1": 16, "finney384": 8, "p521": 4,
}


def curve_fixture(profile):
    code, signature, tx = deque_spend(profile)
    receipt = execute_register(code, [signature], tx.control_block,
                               sighash_context=tx.context, annex=tx.context.annex)
    return Fixture(profile, code, signature, tx, receipt.budget_spent,
                   receipt.decoded_positions, len(code))


def native_input(fixture):
    ctx = fixture.tx.context
    if ctx.leaf_version != DEQUE_LEAF_VERSION:
        raise ValueError(f"{fixture.name} has an unexpected leaf version")
    items = [fixture.stream, fixture.program, fixture.tx.control_block]
    if ctx.annex is not None:
        items.append(ctx.annex)
    # The release benchmark receives the decoded program for every transport.
    remaining = register_work_budget(witness_size(items)) - fixture.work
    fields = (fixture.program.hex(), fixture.stream.hex(), fixture.tx.control_block.hex(),
              (ctx.annex or b"").hex(), ctx.digest(fixture.program, 0xffffffff).hex(),
              str(ctx.version), str(ctx.lock_time),
              str(int.from_bytes(ctx.input_sequence, "little")), "normal", str(remaining))
    return "\n".join(fields) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, help="native regscript_bench")
    parser.add_argument("--stwo-batch", type=Path)
    parser.add_argument("--stwo-plain-call", type=Path)
    parser.add_argument("--stwo-diagnostic", type=Path)
    parser.add_argument("--finney-file", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    fixtures = list(signed_fixtures(args.stwo_batch, args.stwo_plain_call, args.stwo_diagnostic,
                                    args.finney_file))
    fixtures.extend(curve_fixture(name) for name in PROFILES)
    inputs, results = {}, {}
    for f in fixtures:
        ticks = score(f)["ticks"]
        # Time more replays of the short spends to reduce clock noise.
        count = PROFILES.get(f.name, max(2, min(256, 250_000 // ticks)))
        inputs[f.name] = native_input(f)
        results[f.name] = dict(group="native_ec" if f.name in PROFILES else "script",
                               current_work=f.work, ticks=ticks, replays_per_sample=count,
                               batch_wall_ns=[])
    names = list(results)
    for _ in range(7):
        for name in names:
            row = results[name]
            duration = subprocess.check_output([args.binary, str(row["replays_per_sample"])],
                                               input=inputs[name], text=True)
            row["batch_wall_ns"].append(int(duration))
        names = names[1:] + names[:1]
    for row in results.values():
        elapsed = median(row["batch_wall_ns"]) / row["replays_per_sample"]
        row["median_ns_per_spend"] = elapsed
        row["median_ns_per_tick"] = elapsed / row["ticks"]
    report = dict(platform=platform.platform(), machine=platform.machine(),
                  leaf_version="0xda", clock="CLOCK_MONOTONIC",
                  warmup_replays_per_sample=1, fixtures=results)
    out = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(out)
    else:
        print(out, end="")


if __name__ == "__main__":
    main()
