"""Isolated wide-field instruction experiment on the p324_3 theta schedules."""

import argparse
import ctypes
import json
import subprocess
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from theta import theta_isogeny_eval
from field_mul import PRIME, RADIX
from kummer import field_layout
from register_deque import BankOp, bank_op, deque_program
from register_policy import PolicyOp
from register_vm import DEQUE_LEAF_VERSION, _DequeMachine, _Reader, _deque_header, execute_register, policy_op
from fips205_spend import make_p2mr_transaction
from script_vm import ScriptFailure, serialize_witness
from p2mr_transport import encode_program, resolve_program

HERE = Path(__file__).resolve().parent


def candidate(stock, replacements):
    """Keep the same linked main, bank declarations, and BATCH arities."""
    r = _Reader(stock, 0, len(stock))
    count, contribution = _deque_header(r)
    banks = [(r.routine_uint(), r.routine_uint()) for _ in range(count)]
    sizes = [r.routine_uint() for _ in range(r.routine_uint())]
    bodies = [r.take(n) for n in sizes]
    write = bank_op(BankOp.WRITE, 3, 0)
    for operation in replacements:
        assert bodies[operation].endswith(write)
        # Stock VERIFY on any zero-string operand fails. The experiment
        # assigns distinct meanings only to these three failing markers.
        bodies[operation] = policy_op(PolicyOp.VERIFY, 0, 32 + operation) + write
    return deque_program(banks, stock[r.pos:], routines=bodies, contribution=contribution)


class Experiment(_DequeMachine):
    def __init__(self, stream, ctx, code, control, native, width):
        self.width = width
        self.native = native
        self.counts = [0, 0, 0]
        self.directory_counts = [0, 0, 0]
        self.initial = 400000  # Matches Schedule.compile's 100,000 CU.
        super().__init__([stream], ctx, ctx.authenticate_leaf(code, control), None,
                         self.initial, research=False)

    def run_routine(self, code, number, ordinals, if_depth):
        self.directory_counts[number] += 1
        super().run_routine(code, number, ordinals, if_depth)

    def policy_value(self, kind, dst, reader, iteration):
        if kind != PolicyOp.VERIFY or not 32 <= reader.data[reader.pos] <= 34:
            return super().policy_value(kind, dst, reader, iteration)
        operation = reader.byte() - 32
        a, b = self.registers[:2]
        if dst != 0 or len(a) != self.width or len(b) != self.width:
            raise ScriptFailure("invalid field operands")
        self.counts[operation] += 1
        output = ctypes.create_string_buffer(self.width)
        if not self.native(operation, a, b, output):
            raise ScriptFailure("invalid field residue")
        # run() already charged instruction dispatch. Charge and display
        # the native operand I/O separately from any arithmetic tariff.
        self.debit(3 * self.width // 4)
        return output.raw


def differential(native, digits, width):
    inv = pow(RADIX, -1, PRIME)
    cases = list(product((0, 1, PRIME-1, PRIME-2), repeat=2))
    rng = Random(324)
    cases += [(rng.randrange(PRIME), rng.randrange(PRIME)) for _ in range(100)]
    out = ctypes.create_string_buffer(width)
    for a, b in cases:
        for op, val in enumerate((a*b*inv, a+b, a-b)):
            assert native(op, digits(a), digits(b), out)
            assert out.raw == digits(val % PRIME)
    for bad in (digits(PRIME), digits(PRIME + 1), b"\x40" + bytes(width - 1)):
        for op in range(3):
            assert not native(op, bad, digits(1), out)
            assert not native(op, digits(1), bad, out)


def replay(native, stream, stock, replacements, width):
    code = candidate(stock, replacements)
    tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
    tagged = encode_program(code)
    physical = len(serialize_witness([stream, tagged, tx.control_block]))
    assert resolve_program(tagged, tx.control_block, tx.context, physical) == code

    def run(data):
        vm = Experiment(data, tx.context, code, tx.control_block, native, width)
        vm.execute(code, tx.control_block)
        return vm

    vm = run(stream)
    ticks = vm.initial - vm.budget
    if not replacements:
        receipt = execute_register(code, [stream], tx.control_block, sighash_context=tx.context)
        assert receipt.budget_spent == ticks
    else:
        try:
            execute_register(code, [stream], tx.control_block, sighash_context=tx.context)
        except ScriptFailure as error:
            if "policy verification failed" not in str(error):
                raise
        else:
            raise AssertionError("stock VM accepted a candidate instruction")
    for offset in (width-1, 9*width-1, len(stream)-1):
        changed = bytearray(stream)
        changed[offset] ^= 1
        try:
            run(bytes(changed))
        except ScriptFailure as error:
            if "equality" not in str(error):
                raise
        else:
            raise AssertionError("accepted a changed operand or image")
    assert all(n == (vm.directory_counts[i] if i in replacements else 0)
               for i, n in enumerate(vm.counts))
    io_cost = sum(vm.counts) * 3 * width // 4
    print(f"{len(code)} raw / {len(tagged)} tagged; {vm.directory_counts} calls (M/A/S); "
          f"{ticks-io_cost} VM ticks + {io_cost} I/O ticks "
          f"+ tariffs for {vm.counts} native calls")


def main(limbs):
    layout = field_layout(limbs)
    vectors = json.loads((HERE / "theta_kat0.json").read_text())
    with TemporaryDirectory() as directory:
        lib = Path(directory) / "field.so"
        flags = ["-DSIX_LIMBS"] if limbs == 6 else []
        subprocess.run(["cc", *flags, "-std=c99", "-O2", "-fPIC", "-shared",
                        HERE / "theta_isa.c", "-o", lib], check=True)
        native = ctypes.CDLL(str(lib)).theta_field
        native.argtypes = [ctypes.c_uint, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_void_p]
        native.restype = ctypes.c_int
        differential(native, layout.digits, layout.width)
        for mode, fixture in vectors.items():
            coords = fixture["point"] + fixture["inverse_dual_null"] + fixture["image"]
            parts = [bytes.fromhex(q) for q in coords]
            stream = b"".join(layout.digits(int.from_bytes(q[i:i+41], "little") * RADIX % PRIME)
                              for q in parts for i in (0, 41))
            stock = theta_isogeny_eval(True, mode == "dual", limbs)
            for name, operations in (("stock", ()), ("mul", (0,)), ("all", (0, 1, 2))):
                print(mode, name, end=": ")
                replay(native, stream, stock, operations, layout.width)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--limbs", type=int, choices=(6, 11), default=11)
    main(cli.parse_args().limbs)
