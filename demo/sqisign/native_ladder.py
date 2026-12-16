"""Execute SQIsign's three-point challenge ladder as a repeated field formula."""

import argparse
from contextlib import closing
import ctypes as C
import json
from pathlib import Path
from statistics import median
import subprocess
import sys
from time import perf_counter

from field_formula import field_formula
from field_mul import PRIME, RADIX
from fips205_spend import make_p2mr_transaction
from kummer import Schedule, field_layout
from p2mr_transport import encode_program
from register_validation import RegisterInput
from register_vm import BLOCK_COMPUTE_LIMIT, DEQUE_LEAF_VERSION, reserve_transaction
from sample_common import assemble_program

HERE = Path(__file__).resolve().parent
FORMULA = HERE / "ladder_formula.json"
VECTOR = HERE / "ladder_vector.json"
INTERPRETER = HERE.parents[1] / "interpreter"
sys.path.insert(0, str(INTERPRETER))
from conformance import Authenticate, Differential, Digest, Host, Result, Span, Verifier, python_digest


def array_to_ring(base, count):
    return f"REPEAT(0..={count-1}) {{ BREAD r0 b4 i+{base}; WRITE b3 r0; }}"


def field_batch(fields, rounds, prepare, finish, outputs, formula_lines):
    """Call scalar routines with live operands, then collect the named outputs."""
    batch = [f"BATCH(0..={rounds-1}, f0:2, f1:2, f2:2, f{prepare}:0, "
             f"f{finish}:{len(outputs)}, c0:b3, c1:b3) {{", f"INVOKE f{prepare};"]
    cursors = [0, 0]
    oldest = 0

    def operand(cursor, age):
        nonlocal oldest
        oldest = max(oldest, age)
        delta = age - cursors[cursor]
        cursors[cursor] = age
        return f"c{cursor}{delta:+}"

    for index, (routine, a, b, dst) in enumerate(fields.calls):
        if index in formula_lines:
            batch.append(formula_lines[index])
        batch.append(f"INVOKE f{routine} {operand(0, dst-1-a)} {operand(1, dst-1-b)};")
    batch.append(f"INVOKE f{finish} " + " ".join(operand(0, fields.slots-1-slot) for slot in outputs) + ";")
    batch.append("}")
    return "\n        ".join(batch), oldest + 1


def ladder_assembly(formula, limbs, fast=False):
    # Each bit sees X0, the selected X1 or X2, the other point, and A24.x.
    fields = Schedule(True, limbs, fast)
    names = ("P.x", "P.z", "Q.x", "Q.z", "PQ.x", "PQ.z", "A24.x")
    values = {name: (fields.allocate(), fields.allocate()) for name in names}
    methods = {"add": fields.add, "sub": fields.sub, "mul": fields.mul, "sqr": fields.square}

    def lvalue(expr):
        # ec_xDBLADD(&X0, &X1, &X0, &X1, &X2, &A24) is an in-place call.
        name, dot, member = expr.partition(".")
        return {"R": "P", "S": "Q"}.get(name, name) + dot + member

    formula_lines = {}
    for operation, dst, *inputs in formula:
        formula_lines[len(fields.calls)] = f"# {dst} = fp2_{operation}({', '.join(inputs)})"
        values[lvalue(dst)] = methods[operation](*(values[lvalue(arg)] for arg in inputs))

    # X1 is the returned point. A zero bit updates X0 and X2, leaving X1
    # untouched. The reference's 256 trailing zero bits can be omitted.
    bit = "SLICE BYTES[i] r12 r14 0 1; TRUTH r12 r12;"
    prepare = f"""ROUTINE f3 {{
      {bit}
      {array_to_ring(0, 4)}
      IF r12 {{ {array_to_ring(4, 4)} {array_to_ring(8, 4)} }}
      ELSE {{ {array_to_ring(8, 4)} {array_to_ring(4, 4)} }}
      {array_to_ring(12, 2)}
    }}"""

    def write_point(start, reg):
        return " ".join(f"BWRITE b4 {start+i} r{reg+i};" for i in range(4))

    finish = f"""ROUTINE f4 {{
      {bit}
      {write_point(0, 0)}
      IF r12 {{ {write_point(4, 4)} }} ELSE {{ {write_point(8, 4)} }}
    }}"""
    outputs = [slot for name in names[:4] for slot in values[name]]
    ladder_loop, slots = field_batch(fields, 128, 3, 4, outputs, formula_lines)
    width = fields.layout.width
    # ec_ladder3pt rejects a difference point with X=0 or Z=0.
    checks = []
    for age in (8, 10):
        checks.append(f"BREAD r0 b4 {age}; BREAD r1 b4 {age+1}; OR r0 r0 r1; "
                      "EQUAL r0 r0 r10; NOT r0 r0; VERIFY r0;")
    emit = "\n".join(body.rstrip().removesuffix("}") + " WRITE b3 r0; }" for body in fields.layout.bodies)
    return f"""BUDGET 4000000CU; {fields.layout.banks} BANK b3 {width}:{slots}; ARRAY b4 {width}:14;
    {emit} {prepare} {finish}
    MAIN {{
      READ r13 16; BYTEREV r13 r13; MOVE r14 z0;
      REPEAT(0..=127) {{ SLICE BITS[i] r0 r13 0 1; JOIN r14 r0 r14; }}
      REPEAT(0..=13) {{ READ r0 {width}; BWRITE b4 i r0; }}
      CONST r10 0x{bytes(width).hex()}; {" ".join(checks)}
      {ladder_loop}
      REPEAT(0..=3) {{ BREAD r0 b4 i+4; READ r1 {width}; VERIFY_EQUAL r0 r1; }}
    }}
"""


def stream(vector, limbs, zero=False):
    # Input to this internal arithmetic stage is the already-validated basis
    # Q, P, P-Q and normalized A24. Only the 16-byte challenge comes from sig.
    scalar = bytes(16) if zero else bytes.fromhex(vector["scalar_le"])
    pack = field_layout(limbs).digits
    result = bytearray(scalar)
    for name in ("qx", "qz", "px", "pz", "pmqx", "pmqz", "a24x",
                 "px" if zero else "rx", "pz" if zero else "rz"):
        encoded = bytes.fromhex(vector[name])
        if len(encoded) != 82:
            raise ValueError("expected an Fp2 coordinate")
        for pos in (0, 41):
            value = int.from_bytes(encoded[pos:pos+41], "little")
            if value >= PRIME:
                raise ValueError("noncanonical field input")
            result.extend(pack(value * RADIX % PRIME))
    if bytes.fromhex(vector["a24z"]) != b"\x01" + bytes(81) or len(scalar) != 16:
        raise ValueError("expected normalized A24 and a Level I challenge")
    return bytes(result)


def replay(vm, source, vector, limbs, runs=1):
    signed = stream(vector, limbs)
    inputs = [
        ("signed challenge", signed, True),
        ("zero challenge", stream(vector, limbs, True), True),
        ("altered challenge", bytes([signed[0] ^ 1]) + signed[1:], False),
    ]
    for name in ("pmqx", "pmqz"):
        invalid = {**vector, name: bytes(82).hex()}
        inputs.append((f"zero {name}", stream(invalid, limbs), False))

    return replay_cases(vm, source, inputs, f"{limbs} limbs", runs)


def replay_cases(vm, source, inputs, variant, runs):
    """Time the first positive case and check all cases through the stock VM."""
    if runs < 1:
        raise ValueError("expected a positive run count")
    code = assemble_program(source)
    item = encode_program(code)
    tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
    host = Host(tx.context)
    verifier = Verifier()
    verifier.authenticate = host.callback(Authenticate, host.authenticate)
    verifier.digest = host.callback(Digest, python_digest)
    for index, (label, data, expected) in enumerate(inputs):
        physical, decoded = RegisterInput(tx.context, (data, item, tx.control_block)).resolve()
        _, ticks = reserve_transaction([(physical, decoded)], BLOCK_COMPUTE_LIMIT)
        items = (Span * 3)(*(Span.of(v) for v in (data, decoded, tx.control_block)))
        times = []
        for _ in range(runs if index == 0 else 1):
            balance = C.c_uint32(ticks)
            result = Result()
            start = perf_counter()
            valid = vm.lib.rs_verify_pooled(vm.workspace, C.byref(verifier), items, 3, len(item),
                                            C.byref(balance), C.byref(result))
            times.append(perf_counter() - start)
            if host.error:
                raise host.error
            if vm.lib.rs_workspace_error(vm.workspace) or valid != expected:
                raise ValueError(f"unexpected VM result for {label}")
        if valid:
            print(f"{variant}, {label}: {len(code)} raw / {len(item)} tagged program bytes, "
                  f"{physical} witness bytes, {result.spent:,} ticks, {median(times):.4f} s ({len(times)} runs)")
        else:
            print(f"{variant}, {label}: rejected")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--source", type=Path, help="recompile the pinned upstream field formula with Clang")
    cli.add_argument("--export", type=Path, help="directory for the two readable RegScript listings")
    cli.add_argument("--runs", type=int, default=1, help="median timing over this many signed challenges")
    cli.add_argument("--fast", action="store_true", help="use the optimized six-limb arithmetic routines")
    args = cli.parse_args()
    formula = json.loads(FORMULA.read_text())
    if args.source:
        compiled = field_formula(args.source, "src/ec/ref/lvlx/ec.c", "ec_xDBLADD")
        if compiled != formula:
            raise ValueError("Clang formula differs from the shipped schedule")
        formula = compiled
    vector = json.loads(VECTOR.read_text())
    library = Path("build/libregister.so")
    subprocess.run(["make", "-s", str(library)], cwd=INTERPRETER, check=True)
    with closing(Differential(INTERPRETER / library, False, False)) as vm:
        for limbs in ((6,) if args.fast else (11, 6)):
            source = ladder_assembly(formula, limbs, args.fast)
            if args.export:
                args.export.mkdir(parents=True, exist_ok=True)
                suffix = "-fast" if args.fast else ""
                (args.export / f"ladder-{limbs}{suffix}.reg").write_text(source)
            replay(vm, source, vector, limbs, args.runs)


if __name__ == "__main__":
    main()
