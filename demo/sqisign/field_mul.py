"""Run the SQIsign p324_3 Montgomery product in the RegScript VM."""

from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "web" / "wasm"))

from sample_common import assemble_program
from fips205_spend import make_p2mr_transaction
from p2mr_transport import encode_program
from register_vm import DEQUE_LEAF_VERSION, execute_register

PRIME = 3 * 2**324 - 1
RADIX = 2**330
BANKS = "ARRAY b0 8:11; ARRAY b1 8:11; ARRAY b2 8:22;"
ROUTINE = Path(__file__).with_suffix(".reg").read_text()


def digits(value):
    """Big-endian 30-bit digits in four-byte slots."""
    return b"".join(((value >> shift) & (2**30 - 1)).to_bytes(4, "big")
                    for shift in range(300, -1, -30))


def replay():
    program = assemble_program(f"""BUDGET 10000CU; {BANKS}
        {ROUTINE}
        MAIN {{ READ r0 44; READ r1 44; CALL f0; READ r1 44; VERIFY_EQUAL r0 r1; }}""")
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
    rng = Random(324)
    cases = [(a, b) for a in (0, 1, PRIME-2, PRIME-1)
             for b in (0, 1, PRIME-2, PRIME-1)]
    cases.extend((rng.randrange(PRIME), rng.randrange(PRIME)) for _ in range(64))
    inverse = pow(RADIX, -1, PRIME)
    maximum_work = 0
    for a, b in cases:
        stream = digits(a) + digits(b) + digits(a*b*inverse % PRIME)
        receipt = execute_register(program, [stream], tx.control_block, sighash_context=tx.context)
        maximum_work = max(maximum_work, receipt.budget_spent)
    print(f"{len(cases)} products checked; {len(program)} raw / "
          f"{len(encode_program(program))} tagged program bytes; up to {maximum_work} ticks")


if __name__ == "__main__":
    replay()
