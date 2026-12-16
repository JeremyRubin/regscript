"""Lower Level I SQIsign Montgomery x-line operations to RegScript."""

import argparse
from collections.abc import Callable
from dataclasses import dataclass
import json
from pathlib import Path

import field_fast
from field_mul import BANKS, PRIME, RADIX, ROUTINE, digits
from sample_common import assemble_program
from register_vm import DEQUE_LEAF_VERSION, execute_register
from fips205_spend import make_p2mr_transaction
from p2mr_transport import encode_program, resolve_program
from script_vm import ScriptFailure, serialize_witness


# b0-b2 and r0-r10 are scratch for all three scalar field operations.
# b3 holds canonical Montgomery residues between calls.
def linear_routine(number, subtract):
    operation = "SUB" if subtract else "ADD"
    # For addition the loop computes u = a+b+1. If u >= p+1,
    # subtract 3*2^324 from its top digit. Otherwise remove the unit.
    # For subtraction, a negative difference needs +3*2^324-1.
    subtract_one = """
        MOVE r4 z8;
        REPEAT(0..=10) {
          BREAD r2 b2 i; ADD r2 r2 r10; ADD r2 r2 r4;
          SLICE BITS r4 r2 0 34 PAD 8; AND r2 r2 r10; BWRITE b2 i r2;
        }"""
    if subtract:
        reduce = f"LT r5 r2 b0; IF r5 {{ ADD r2 r2 r9; BWRITE b2 10 r2; {subtract_one} }}"
    else:
        reduce = f"LT r5 r2 r9; IF r5 {{ {subtract_one} }} ELSE {{ SUB r2 r2 r9; BWRITE b2 10 r2; }}"
    return f"""ROUTINE f{number} {{
      CONST r8 0x0000000040000000; CONST r9 0x0000000003000000;
      CONST r10 0x000000003fffffff;
      REPEAT(0..=10) {{
        SLICE BYTES[i] r2 r0 0 4 PAD 8; BWRITE b0 10-i r2;
        SLICE BYTES[i] r2 r1 0 4 PAD 8; BWRITE b1 10-i r2;
      }}
      ADD r4 b0 b{0 if subtract else 1};
      REPEAT(0..=9) {{
        {operation} r2 b0[i] b1[i]; ADD r2 r2 r4; ADD r2 r2 r8;
        SLICE BITS r4 r2 0 34 PAD 8; SUB r4 r4 b1;
        AND r2 r2 r10; BWRITE b2 i r2;
      }}
      BREAD r2 b0 10; BREAD r3 b1 10; {operation} r2 r2 r3; ADD r2 r2 r4;
      BWRITE b2 10 r2; {reduce}
      MOVE r0 z0;
      REPEAT(0..=10) {{
        BREAD r2 b2 10-i; SLICE BYTES r2 r2 4 4; JOIN r0 r0 r2;
      }}
    }}"""


@dataclass(frozen=True)
class FieldLayout:
    width: int
    banks: str
    bodies: tuple[str, str, str]
    digits: Callable[[int], bytes]


def field_layout(limbs, fast=False):
    if fast and limbs != 6:
        raise ValueError("the fast schedule requires six limbs")
    if limbs == 11:
        return FieldLayout(44, BANKS, (ROUTINE, linear_routine(1, False), linear_routine(2, True)), digits)
    if limbs == 6:
        # Both schedules place their field-value history in b3.
        multiply = field_fast.row_routine if fast else field_fast.routine
        return FieldLayout(48, field_fast.BANKS + " BANK b2 1:1;",
                           (multiply(), field_fast.linear_routine(1, False, fast=fast),
                            field_fast.linear_routine(2, True, fast=fast)), field_fast.digits)
    raise ValueError("expected 6 or 11 field limbs")


class Schedule:
    """Store Fp intermediates in b3 and schedule operations on their limbs."""

    def __init__(self, batched, limbs=11, fast=False):
        self.layout = field_layout(limbs, fast=fast)
        self.batched = batched
        self.rows = []
        self.calls = []
        self.slots = 0
        self.max_age = 0

    def allocate(self):
        slot = self.slots
        self.slots += 1
        return slot

    def flush(self):
        if not self.calls:
            return
        cursors = [0, 0]
        self.rows.append("BATCH(0..=0, f0:2, f1:2, f2:2, c0:b3, c1:b3) {")
        for routine, a, b, dst in self.calls:
            # WRITE advances the head after each call. Cursor ages are
            # numerical positions measured from the current newest slot.
            ages = [dst - 1 - a, dst - 1 - b]
            self.max_age = max(self.max_age, *ages)
            self.rows.append(f"INVOKE f{routine} c0{ages[0]-cursors[0]:+} c1{ages[1]-cursors[1]:+};")
            cursors = ages
        self.rows.append("}")
        self.calls.clear()

    def input(self):
        self.flush()
        slot = self.allocate()
        write = "WRITE b3 r0;" if self.batched else f"BWRITE b3 {slot} r0;"
        self.rows.append(f"READ r0 {self.layout.width}; {write}")
        return slot

    def operation(self, routine, a, b):
        dst = self.allocate()
        if self.batched:
            self.calls.append((routine, a, b, dst))
        else:
            self.rows.append(f"BREAD r0 b3 {a}; BREAD r1 b3 {b}; CALL f{routine}; BWRITE b3 {dst} r0;")
        return dst

    def add(self, a, b):
        return tuple(self.operation(1, x, y) for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple(self.operation(2, x, y) for x, y in zip(a, b))

    def mul(self, a, b):
        # i^2 = -1. Recover the cross term with one Karatsuba product.
        ac = self.operation(0, a[0], b[0])
        bd = self.operation(0, a[1], b[1])
        a_sum = self.operation(1, *a)
        b_sum = self.operation(1, *b)
        both = self.operation(0, a_sum, b_sum)
        real = self.operation(2, ac, bd)
        cross = self.operation(2, both, ac)
        return real, self.operation(2, cross, bd)

    def square(self, a):
        plus = self.operation(1, *a)
        minus = self.operation(2, *a)
        ab = self.operation(0, *a)
        return self.operation(0, plus, minus), self.operation(1, ab, ab)

    def check(self, pair):
        self.flush()
        for slot in pair:
            age = self.slots - 1 - slot if self.batched else slot
            self.max_age = max(self.max_age, age)
            self.rows.append(f"BREAD r0 b3 {age}; READ r1 {self.layout.width}; VERIFY_EQUAL r0 r1;")

    def compile(self):
        self.flush()
        bodies = list(self.layout.bodies)
        if self.batched:
            for number, body in enumerate(bodies):
                bodies[number] = body.rstrip().removesuffix("}") + " WRITE b3 r0; }"
        source = "\n".join(self.rows)
        storage = (f"BANK b3 {self.layout.width}:{self.max_age + 1};" if self.batched else
                   f"ARRAY b3 {self.layout.width}:{self.slots};")
        return assemble_program(f"""BUDGET 100000CU; {self.layout.banks} {storage}
            {" ".join(bodies)}
            MAIN {{ {source} }}""")


def xdouble(batched, limbs=11):
    """ec_xDBL_A24 with normalized A24 = (A+2)/4 over Fp2."""
    s = Schedule(batched, limbs)
    x, z, a24 = [(s.input(), s.input()) for _ in range(3)]
    plus = s.square(s.add(x, z))
    minus = s.square(s.sub(x, z))
    delta = s.sub(plus, minus)
    s.check(s.mul(plus, minus))
    s.check(s.mul(delta, s.add(minus, s.mul(delta, a24))))
    return s.compile()


def four_isogeny(batched, limbs=11):
    """Construct iso_xisog_4 and evaluate iso_xeval_4 on one point."""
    s = Schedule(batched, limbs)
    x, z, qx, qz = [(s.input(), s.input()) for _ in range(4)]
    xx, zz = s.square(x), s.square(z)
    s.check(s.mul(s.add(zz, xx), s.sub(zz, xx)))
    s.check(s.square(zz))
    k1, k2 = s.sub(x, z), s.add(x, z)
    twice = s.add(zz, zz)
    k0 = s.add(twice, twice)

    u, v = s.add(qx, qz), s.sub(qx, qz)
    a, b = s.mul(u, k1), s.mul(v, k2)
    c = s.mul(s.mul(u, v), k0)
    plus, minus = s.square(s.add(a, b)), s.square(s.sub(a, b))
    s.check(s.mul(s.add(c, plus), plus))
    s.check(s.mul(minus, s.sub(c, minus)))
    return s.compile()


def replay(program_bytes, inputs, outputs, limbs=11):
    pack = field_layout(limbs).digits

    def encode(value):
        return pack(value * RADIX % PRIME)

    stream = b"".join(encode(value) for pair in (*inputs, *outputs) for value in pair)
    tx = make_p2mr_transaction(program_bytes, leaf_version=DEQUE_LEAF_VERSION)

    tagged = encode_program(program_bytes)
    physical = len(serialize_witness([stream, tagged, tx.control_block]))
    assert resolve_program(tagged, tx.control_block, tx.context, physical) == program_bytes

    def run(data):
        return execute_register(program_bytes, [data], tx.control_block, sighash_context=tx.context)

    receipt = run(stream)
    try:
        run(stream[:-1] + bytes([stream[-1] ^ 1]))
    except ScriptFailure as failure:
        if "equality" not in str(failure):
            raise
    else:
        raise AssertionError("accepted an altered output coordinate")
    return len(tagged), receipt.budget_spent


def check(limbs=11):
    kat = json.loads(Path(__file__).with_name("kummer_kat0.json").read_text())
    points = {}
    for name, hex_string in kat.items():
        encoded = bytes.fromhex(hex_string)
        points[name] = tuple(int.from_bytes(encoded[i:i+41], "little") for i in (0, 41))
    for kernel, inputs, outputs in (
        (xdouble, ("dx", "dz", "a24"), ("ex", "ez")),
        (four_isogeny, ("kx", "kz", "qx", "qz"), ("bx", "bz", "rx", "rz")),
    ):
        for batched in (False, True):
            code = kernel(batched, limbs)
            tagged, work = replay(code, [points[k] for k in inputs], [points[k] for k in outputs], limbs)
            print(f"{kernel.__name__} {'BATCH' if batched else 'CALL'}: {len(code)} raw, "
                  f"{tagged} tagged bytes, {work} ticks")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--limbs", type=int, choices=(6, 11), default=11)
    check(cli.parse_args().limbs)
