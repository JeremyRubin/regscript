"""Replay theta_isogeny_eval from the SQIsign p324_3 KAT 0 verification.

Each vector records the first call with the given dual_domain_bool during
verification in nist-v3 (6d017708). Each fp2_encode field contains the real
and imaginary coordinates as two 41-byte little-endian residues.
"""

import argparse
import json
from pathlib import Path

from kummer import Schedule, replay


def hadamard(schedule, point):
    x, y, z, t = point
    xy_plus, xy_minus = schedule.add(x, y), schedule.sub(x, y)
    zt_plus, zt_minus = schedule.add(z, t), schedule.sub(z, t)
    return (schedule.add(xy_plus, zt_plus), schedule.add(xy_minus, zt_minus),
            schedule.sub(xy_plus, zt_plus), schedule.sub(xy_minus, zt_minus))


def theta_isogeny_eval(batched, dual_domain, limbs=11, fast=False):
    schedule = Schedule(batched, limbs, fast=fast)
    point = [(schedule.input(), schedule.input()) for _ in range(4)]
    inverse_dual_null = [(schedule.input(), schedule.input()) for _ in range(4)]
    if dual_domain:
        point = hadamard(schedule, point)
    squared_theta = hadamard(schedule, [schedule.square(q) for q in point])
    image = [schedule.mul(q, coefficient) for q, coefficient in zip(squared_theta, inverse_dual_null)]
    for coordinate in image:
        schedule.check(coordinate)
    return schedule.compile()


def main(limbs=11, fast=False):
    def decode(coordinates):
        fields = map(bytes.fromhex, coordinates)
        return [(int.from_bytes(f[:41], "little"), int.from_bytes(f[41:], "little")) for f in fields]

    vectors = json.loads(Path(__file__).with_name("theta_kat0.json").read_text())
    for mode, fixture in vectors.items():
        for batched in (False, True):
            code = theta_isogeny_eval(batched, mode == "dual", limbs, fast=fast)
            tagged, ticks = replay(code, decode(fixture["point"] + fixture["inverse_dual_null"]),
                                   decode(fixture["image"]), limbs)
            print(f"theta_isogeny_eval {mode} {'BATCH' if batched else 'CALL'}: "
                  f"{len(code)} raw bytes, {tagged} tagged bytes, {ticks} ticks")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--limbs", type=int, choices=(6, 11))
    cli.add_argument("--fast", action="store_true", help="use row products and early borrow termination (six limbs)")
    args = cli.parse_args()
    if args.fast and args.limbs == 11:
        cli.error("--fast requires six limbs")
    main(args.limbs or (6 if args.fast else 11), fast=args.fast)
