"""Evaluate the theta Hadamard transform four coordinates at a time."""

import json
from pathlib import Path

from field_fast import BANKS, digits, row_routine
from field_mul import assemble_program, PRIME
from kummer import Schedule, replay



def butterfly():
    # Add 2*p's redundant digits to x once. This keeps all four outputs
    # unsigned independently in each radix position, even before carrying.
    code = ["ROUTINE f4 { REPEAT(0..=5) {"]
    code += [f"SLICE BYTES[i] r{6+i} r{i} 0 8;" for i in range(4)]
    code += ["ADD r6 r6 r4; MOVE r4 r5;",
             "ADD r10 r6 r7; SUB r11 r6 r7; ADD r12 r8 r9; SUB r13 r8 r9;",
             "ADD r6 r10 r12; ADD r7 r11 r13; SUB r8 r10 r12; SUB r9 r11 r13;"]
    code += [f"WRITE b{i+4} r{i+6};" for i in range(4)]
    code.append("}")
    for i in range(4, 8):
        code.append("JOIN r0 " + " ".join(f"b{i}[{j}]" for j in range(5, -1, -1)) + "; WRITE b3 r0;")
    return "\n".join(code + ["}"])


def canonicalize():
    # Normalize the redundant digits to an integer and reduce modulo p.
    code = ["ROUTINE f3 { CONST r8 0x007fffffffffffff;"]
    for i in range(6):
        code.append(f"SLICE BYTES r{2+i} r0 {8*(5-i)} 8;")
        if i:
            code.append(f"ADD r{2+i} r{2+i} r9;")
        if i != 5:
            code.append(f"SLICE BITS r9 r{2+i} 0 9 PAD 8; AND r{2+i} r{2+i} r8;")
    # Subtract q*p by removing q*D from the top digit and adding q to the
    # bottom. For n <= 54, floor(n/3) = floor(171*n/512).
    code += ["CONST r11 0x0006000000000000;",
             "SLICE BITS r9 r7 0 15 PAD 8; CONST r10 0x00000000000000ab; MUL r9 r10 r9 r10; SLICE BITS r9 r9 0 55 PAD 8;",
             "MUL r10 r12 r9 r11; SUB r7 r7 r10; ADD r2 r2 r9;",
             "LT r9 r8 r2; IF r9 {"]
    for i in range(2, 7):
        code.append(f"SLICE BITS r9 r{i} 0 9 PAD 8; AND r{i} r{i} r8; ADD r{i+1} r{i+1} r9;")
    code += ["NUMEQUAL r9 r7 r11; IF r9 { MOVE r7 z8; ADD r2 r2 b1; } }",
             "JOIN r0 r7 r6 r5 r4 r3 r2;",
             f"CONST r9 0x{digits(PRIME).hex()}; EQUAL r9 r0 r9;",
             "IF r9 { JOIN r0 z8 z8 z8 z8 z8 z8; } WRITE b3 r0; }"]
    return "\n".join(code)


def lazy_linear(sub):
    code = [f"ROUTINE f{2 if sub else 1} {{"]

    for i in range(6):
        d = f"r{4+i}"
        code += [f"SLICE BYTES {d} r0 {8*i} 8; SLICE BYTES r10 r1 {8*i} 8;"]
        if sub:
            code.append(f"ADD {d} {d} r{3 if i == 0 else 2}; SUB {d} {d} r10;")
        else:
            code.append(f"ADD {d} {d} r10;")
    return "\n".join(code + ["JOIN r0 r4 r5 r6 r7 r8 r9; WRITE b3 r0; }"])


class LazySchedule(Schedule):
    def __init__(self):
        super().__init__(True, 6, fast=True)
        self.bounds = {}


    def flush(self):
        if not self.calls:
            return
        cursors = [0, 0]
        self.rows.append("BATCH(0..=0, f0:2, f1:2, f2:4, f3:1, c0:b3, c1:b3) {")
        for routine, a, b, dst in self.calls:
            args = []
            for j, slot in enumerate([a] if routine == 3 else [a, b]):
                age = dst - slot - 1
                self.max_age = max(self.max_age, age)
                args.append(f"c{j}{age - cursors[j]:+}")
                cursors[j] = age
            if routine == 2:
                level = self.bounds.get(b, 1)
                args += [f"0x{level*((1<<55)-1):016x}", f"0x{level*((3<<49)-1):016x}"]
            self.rows.append(f"INVOKE f{routine} {' '.join(args)};")
        self.rows.append("}")
        self.calls.clear()

    def transform(self, point):
        outputs = []
        for slots in zip(*point):
            self.flush()
            level = max(self.bounds.get(slot, 1) for slot in slots)
            args = []
            for cursor, slot in enumerate(slots):
                age = self.slots - 1 - slot
                args.append(f"c{cursor}{age:+}")
                self.max_age = max(self.max_age, age)
            args += [f"0x{2*level*((3<<49)-1):016x}", f"0x{2*level*((1<<55)-1):016x}"]
            self.rows.append("BATCH(0..=0, f4:6, c0:b3, c1:b3, c2:b3, c3:b3) { INVOKE f4 "
                             + " ".join(args) + "; }")
            result = [self.allocate() for _ in range(4)]
            for slot in result:
                self.bounds[slot] = 6*level
            outputs.append(result)
        return list(zip(*outputs))

    def operation(self, routine, a, b):
        if routine == 0:
            if self.bounds.get(a, 1) > self.bounds.get(b, 1):
                a, b = b, a
            if self.bounds.get(a, 1) > 18 or self.bounds.get(b, 1) > 18:
                raise ValueError("excessive lazy bound")
            return super().operation(0, a, b)
        dst = super().operation(routine, a, b)
        if routine in (1, 2):
            self.bounds[dst] = self.bounds.get(a, 1) + self.bounds.get(b, 1)
        return dst

    def check(self, pair):
        super().check(tuple(self.operation(3, s, s) for s in pair))

    def compile(self):
        self.flush()
        bodies = [row_routine(lazy=True).rstrip().removesuffix("}") + " WRITE b3 r0; }",
                  lazy_linear(False), lazy_linear(True), canonicalize(), butterfly()]
        return assemble_program(" ".join([
            "BUDGET 100000CU;", BANKS, "BANK b2 8:1;", f"BANK b3 48:{self.max_age+1};", " ".join(f"BANK b{i} 8:6;" for i in range(4, 8)),
            *bodies, "MAIN { CONST r0 0x0000000000000200; PUSH b2 r0;", *self.rows, "}",
        ]))


def program(dual_domain):
    s = LazySchedule()
    point = [(s.input(), s.input()) for _ in range(4)]
    coefficients = [(s.input(), s.input()) for _ in range(4)]
    if dual_domain:
        point = s.transform(point)
    theta = s.transform([s.square(q) for q in point])
    for a, b in zip(theta, coefficients):
        s.check(s.mul(a, b))
    return s.compile()


def check():
    def decode(arr):
        return [(int.from_bytes(f[:41], "little"), int.from_bytes(f[41:], "little"))
                for f in map(bytes.fromhex, arr)]

    fixtures = json.loads(Path(__file__).with_name("theta_kat0.json").read_text())
    for mode, v in fixtures.items():
        code = program(mode == "dual")
        tagged, ticks = replay(code, decode(v["point"] + v["inverse_dual_null"]), decode(v["image"]), 6)
        print(f"{mode}: {len(code)} raw, {tagged} tagged, {ticks} ticks")


if __name__ == "__main__":
    check()
