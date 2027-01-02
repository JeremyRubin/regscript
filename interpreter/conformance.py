"""Compare release-leaf executions from the demo test suite to the C VM."""

import argparse
from contextlib import closing
import ctypes as C
from enum import IntEnum
import hashlib
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
DEMO = HERE.parent / "demo"
sys.path.insert(0, str(DEMO))

import register_vm
from curves.curve_registry import NAMED_DOMAINS
from curves.custom_domain import decode_domain
from curves.schnorr import check_bip340schnorr
from register_auth import TxFields, selected_path, tx_field
from register_encoding import TxField, sighash as encode_sighash
from script_vm import ScriptFailure


class Scan(IntEnum):
    INVALID = 0
    COMPLETE = 1
    SUCCESS = 2


class Span(C.Structure):
    _fields_ = [("data", C.c_void_p), ("len", C.c_size_t)]

    @classmethod
    def of(cls, value):
        # The ctypes pointer retains the backing bytes, including embedded NULs.
        return cls(C.cast(C.c_char_p(bytes(value)), C.c_void_p), len(value))

    def bytes(self):
        return C.string_at(self.data, self.len)


class InputCost(C.Structure):
    _fields_ = [("ticks", C.c_uint32), ("extra_weight", C.c_uint32)]


class ComputeInput(C.Structure):
    _fields_ = [("physical_witness_bytes", C.c_size_t), ("program", C.POINTER(Span))]


class Curve(C.Structure):
    _fields_ = [("id", C.c_int), ("width", C.c_uint), ("descriptor", Span)]


User = C.c_void_p
Output = C.POINTER(C.c_uint8)
Parts = C.POINTER(Span)
Authenticate = C.CFUNCTYPE(C.c_bool, User, Span, Span, Span)
Sighash = C.CFUNCTYPE(C.c_bool, User, C.c_uint8, C.c_uint32, Output)
Digest = C.CFUNCTYPE(C.c_bool, User, Parts, C.c_size_t, Output)
Chain = C.CFUNCTYPE(C.c_bool, User, Parts, C.c_size_t, Span, C.c_uint, C.c_uint, C.c_uint, Output)
Domain = C.CFUNCTYPE(C.c_bool, User, Span)
Schnorr = C.CFUNCTYPE(C.c_bool, User, C.POINTER(Curve), Span, Span, Span, C.POINTER(C.c_bool))
Put = C.CFUNCTYPE(C.c_bool, User, Output, Span)
Get = C.CFUNCTYPE(C.c_size_t, User, Output, Output, C.c_size_t)
Clear = C.CFUNCTYPE(C.c_bool, User)


class CellStore(C.Structure):
    _fields_ = [("user", User), ("put", Put), ("get", Get), ("clear", Clear)]


def file_store(directory):
    """Store each large cell under its SHA256 name in a private directory."""
    def path(key):
        return directory / C.string_at(key, 32).hex()

    def put(_, key, value):
        try:
            with path(key).open("xb") as cell:
                return cell.write(value.bytes()) == value.len
        except FileExistsError:
            return True
        except OSError:
            return False

    def get(_, key, out, capacity):
        try:
            with path(key).open("rb") as cell:
                value = cell.read(capacity + 1)
        except OSError:
            return 0
        if len(value) > capacity:
            return 0
        C.memmove(out, value, len(value))
        return len(value)

    def clear(_):
        try:
            with os.scandir(directory) as entries:
                for entry in entries:
                    os.unlink(entry.path)
            return True
        except OSError:
            return False

    return CellStore(None, Put(put), Get(get), Clear(clear))


StatusAuthenticate = C.CFUNCTYPE(C.c_int, User, Span, Span, Span)
StatusSighash = C.CFUNCTYPE(C.c_int, User, C.c_uint8, C.c_uint32, Output)
StatusDomain = C.CFUNCTYPE(C.c_int, User, Span)
StatusTransaction = C.CFUNCTYPE(C.c_int, User, C.c_uint, C.c_uint64, Parts)
Transaction = C.CFUNCTYPE(C.c_bool, User, C.c_uint, C.c_uint64, Parts)


class HostServices(C.Structure):
    _fields_ = [("user", User), ("version", C.c_uint32), ("lock_time", C.c_uint32),
                ("sequence", C.c_uint32), ("authenticate", StatusAuthenticate),
                ("sighash", StatusSighash), ("domain", StatusDomain),
                ("digest", Digest), ("chain", Chain), ("schnorr", Schnorr),
                ("transaction", StatusTransaction)]


class Verifier(C.Structure):
    _fields_ = [("user", User), ("version", C.c_uint32), ("lock_time", C.c_uint32),
                ("sequence", C.c_uint32), ("authenticate", Authenticate), ("sighash", Sighash),
                ("digest", Digest), ("chain", Chain), ("domain", Domain), ("schnorr", Schnorr),
                ("pages", C.c_void_p), ("transaction", Transaction)]


class Result(C.Structure):
    _fields_ = [(name, C.c_uint32) for name in
                ("spent", "remaining", "dispatches", "hash_calls", "hash_blocks")]

    def report(self):
        return register_vm.RegisterResult(*(getattr(self, name) for name, _ in self._fields_))


def python_digest(_, parts, count, output):
    digest = hashlib.sha256()
    for i in range(count):
        digest.update(parts[i].bytes())
    C.memmove(output, digest.digest(), digest.digest_size)
    return True


class Host:
    """Bitcoin transaction and curve services for a single validation."""

    def __init__(self, context, tx_inputs=None):
        self.context = context
        self.tx_inputs = tx_inputs
        self.program = None
        self.error = None

    def callback(self, prototype, method):
        # ctypes would otherwise discard Python exceptions and return an
        # undefined boolean to C. Re-raise unexpected host errors after rs_verify.
        def checked(*args):
            try:
                return method(*args)
            except Exception as error:
                self.error = error
                return 2 if prototype in (StatusAuthenticate, StatusSighash, StatusDomain, StatusTransaction) else False
        return prototype(checked)

    def authenticate(self, _, program, control, annex):
        if self.context.leaf_version != register_vm.DEQUE_LEAF_VERSION:
            return False
        if self.context.annex != (annex.bytes() or None):
            return False
        self.program = program.bytes()
        try:
            leaf = self.context.authenticate_leaf(self.program, control.bytes())
        except ScriptFailure:
            return False
        self.fields = TxFields.authenticated(self.context, leaf, control.bytes(), self.tx_inputs)
        return True

    def transaction(self, _, field, index, output):
        try:
            if field == 0x100:  # The internal path request used by LOADPATH.
                value = selected_path(self.fields.inputs, index).siblings
            else:
                value = tx_field(self.context, self.fields, TxField(field), index)
        except ScriptFailure:
            return False
        # The verifier borrows this span through the next callback.
        self.reply = Span.of(value)
        output[0] = self.reply
        return True

    def sighash(self, _, flag, site, output):
        assert self.program is not None
        try:
            result = self.context.digest(self.program, site, flag)
        except ValueError:
            return False
        C.memmove(output, result, 32)
        return True

    def domain(self, _, descriptor):
        try:
            decode_domain(descriptor.bytes(), lambda units: None)
        except ValueError:
            return False
        return True

    def schnorr(self, _, selected, pk, sig, msg, valid):
        curve = selected.contents
        domain = (decode_domain(curve.descriptor.bytes(), lambda units: None)
                  if curve.id == -1 else NAMED_DOMAINS[curve.id])
        assert curve.width == domain.width
        valid[0] = check_bip340schnorr(domain, pk.bytes(), sig.bytes(), msg.bytes(), debit=lambda units: None)
        return True


class Differential:
    def __init__(self, library, use_openssl, native_curve, prealloc=1000, off_device=False):
        lib = C.CDLL(str(library.resolve()))
        lib.rs_workspace_destroy.argtypes = [C.c_void_p]
        lib.rs_workspace_destroy.restype = None
        lib.rs_workspace_error.argtypes = [C.c_void_p]
        lib.rs_workspace_error.restype = C.c_int
        lib.rs_scan_program.argtypes = [C.c_void_p, Span]
        lib.rs_scan_program.restype = C.c_int
        lib.rs_verify.argtypes = [C.c_void_p, C.POINTER(Verifier), Parts, C.c_size_t, C.POINTER(Result)]
        lib.rs_verify.restype = C.c_bool
        lib.rs_verify_spend.argtypes = [C.c_void_p, C.POINTER(HostServices), Parts, C.c_size_t,
                                        Parts, C.POINTER(Result)]
        lib.rs_verify_spend.restype = C.c_int
        ticks = C.POINTER(C.c_uint32)
        lib.rs_input_cost.argtypes = [C.c_size_t, Span, C.POINTER(InputCost)]
        lib.rs_input_cost.restype = C.c_int
        lib.rs_reserve_transaction.argtypes = [ticks, C.POINTER(ComputeInput), C.c_size_t, ticks]
        lib.rs_reserve_transaction.restype = C.c_bool
        lib.rs_verify_pooled.argtypes = [C.c_void_p, C.POINTER(Verifier), Parts, C.c_size_t,
                                        C.c_size_t, ticks, C.POINTER(Result)]
        lib.rs_verify_pooled.restype = C.c_bool
        self.lib = lib
        self.digest = Digest(("rs_openssl_digest", lib)) if use_openssl else None
        self.chain = Chain(("rs_openssl_chain", lib)) if use_openssl else Chain()
        self.domain = Domain(("rs_native_domain", lib)) if native_curve else None
        self.schnorr = Schnorr(("rs_native_schnorr", lib)) if native_curve else None
        self.reference = register_vm.execute_register
        self.accepted = self.rejected = 0
        self.directory = None
        self.store = None
        if off_device:
            create = getattr(lib, "rs_workspace_create_hash_cells", None)
            if create is None:
                raise RuntimeError("--off-device requires a library linked with hash_cells.c")
            create.argtypes = [C.c_size_t, C.POINTER(CellStore)]
            create.restype = C.c_void_p
            self.directory = TemporaryDirectory(prefix="rs-cells-")
            self.store = file_store(Path(self.directory.name))
            self.workspace = create(prealloc, C.byref(self.store))
        else:
            lib.rs_workspace_create_memory.argtypes = [C.c_size_t]
            lib.rs_workspace_create_memory.restype = C.c_void_p
            self.workspace = lib.rs_workspace_create_memory(prealloc)
        if not self.workspace:
            if self.directory:
                self.directory.cleanup()
            raise RuntimeError("C workspace creation failed")

    def close(self):
        self.lib.rs_workspace_destroy(self.workspace)
        self.workspace = None
        if self.directory:
            self.directory.cleanup()

    def scan(self, program):
        """Classify the decoded program independently of funding and execution."""
        return Scan(self.lib.rs_scan_program(self.workspace, Span.of(program)))

    def verify(self, verifier, wire, result=None):
        valid = self.lib.rs_verify(self.workspace, C.byref(verifier), wire, len(wire), result)
        error = self.lib.rs_workspace_error(self.workspace)
        if error:
            raise RuntimeError(f"C workspace error {error}")
        return valid

    def spend(self, host, wire, result, decoded=None):
        context = host.context
        sequence = int.from_bytes(context.input_sequence or b"\xff" * 4, "little")
        services = HostServices(None, context.version, context.lock_time, sequence,
                                host.callback(StatusAuthenticate, host.authenticate),
                                host.callback(StatusSighash, host.sighash),
                                host.callback(StatusDomain, self.domain or host.domain),
                                self.digest or host.callback(Digest, python_digest), self.chain,
                                self.schnorr or host.callback(Schnorr, host.schnorr),
                                host.callback(StatusTransaction, host.transaction))
        status = self.lib.rs_verify_spend(self.workspace, C.byref(services), wire,
                                          len(wire), decoded, C.byref(result))
        if host.error is not None:
            raise host.error
        if status not in (0, 1):
            raise RuntimeError("C verification host error")
        return status == 1

    def execute(self, program, initial_stack, control_block, *, sighash_context, annex=None, research=False,
                compute_ticks=None, physical_program_bytes=None, schedule=None, plan=None, tx_inputs=None):
        context = sighash_context
        if research or context.leaf_version != register_vm.DEQUE_LEAF_VERSION:
            raise ValueError("the C verifier only supports the 0xda leaf")

        items = [*initial_stack, program, control_block]
        if annex is not None:
            items.append(annex)
        wire = (Span * len(items))(*(Span.of(value) for value in items))
        host = Host(context, tx_inputs)
        result = Result()
        if compute_ticks is None:
            valid = self.spend(host, wire, result)
        else:
            # Exact-meter tests supply the decoded bytes and initial ticks.
            sequence = int.from_bytes(context.input_sequence or b"\xff" * 4, "little")
            verifier = Verifier(None, context.version, context.lock_time, sequence,
                                host.callback(Authenticate, host.authenticate),
                                host.callback(Sighash, host.sighash),
                                self.digest or host.callback(Digest, python_digest), self.chain,
                                self.domain or host.callback(Domain, host.domain),
                                self.schnorr or host.callback(Schnorr, host.schnorr),
                                None, host.callback(Transaction, host.transaction))
            remaining = C.c_uint32(compute_ticks)
            physical = len(program) if physical_program_bytes is None else physical_program_bytes
            valid = self.lib.rs_verify_pooled(self.workspace, C.byref(verifier), wire, len(wire),
                                              physical, C.byref(remaining), C.byref(result))
            if remaining.value != result.remaining or (not valid and remaining.value):
                raise AssertionError("C pooled balance differs from its receipt")
            if self.lib.rs_workspace_error(self.workspace):
                raise RuntimeError("C pooled verification workspace error")
        if host.error is not None:
            raise host.error
        try:
            expected = self.reference(program, initial_stack, control_block, sighash_context=context, annex=annex,
                                      compute_ticks=compute_ticks, physical_program_bytes=physical_program_bytes,
                                      tx_inputs=tx_inputs)
        except ScriptFailure as error:
            if valid:
                raise AssertionError(f"C accepted, reference rejected: {error}") from error
            self.rejected += 1
            raise
        if not valid:
            raise AssertionError(f"C rejected a reference success (expected {expected})")
        structural = Scan.SUCCESS if register_vm.scan_program(program)[2] else Scan.COMPLETE
        if self.scan(program) != structural:
            raise AssertionError(f"C scan disagrees with reference {structural.name}")
        if result.report() != expected:
            raise AssertionError(f"C {result.report()} differs from reference {expected}")
        self.accepted += 1
        if schedule is not None or plan is not None:
            # An exact-meter call has only the length of the original item.
            # Test the public ABI with the actual tape in test_compact_page_reads.
            return self.reference(program, initial_stack, control_block, sighash_context=context,
                                  annex=annex, compute_ticks=compute_ticks,
                                  physical_program_bytes=physical_program_bytes,
                                  schedule=schedule, plan=plan, tx_inputs=tx_inputs)
        return result.report()


def host_contract_tests(vm):
    """Check the host/VM failure boundary and compact witness handling."""
    from register_encoding import constant, hash_segments, policy_op, schnorr_verify, verify, verify_equal
    from register_policy import PolicyOp

    def execute(program, verifier, control=b"\xdb", annex=None, *, result=None):
        items = [b"", program, control]
        if annex is not None:
            items.append(annex)
        witness = (Span * len(items))(*map(Span.of, items))
        if vm.store is not None and not verifier.digest:
            verifier.digest = vm.digest or Digest(python_digest)
        return vm.verify(verifier, witness, result)

    class HostContractTests(unittest.TestCase):
        def test_scan_distinguishes_success_from_empty_main(self):
            from register_deque import Routine, call_routine, deque_program
            verifier = Verifier()
            verifier.authenticate = Authenticate(lambda *_: True)
            # Forward calls are markers even inside an otherwise unused definition.
            forward = deque_program([], b"\x52\x20", routines=(Routine(call_routine(1)), Routine(b"\x52\x20")))
            for program, scan in (
                (b"\x00", Scan.COMPLETE),
                (b"\x00\xf0", Scan.SUCCESS),
                (b"\x00\x53\x11\x00\x01\xf0", Scan.SUCCESS),  # Untaken ELSE
                (forward, Scan.SUCCESS),
                (b"\x00\xd0\x4f\x52\x20", Scan.SUCCESS),  # Unassigned TXGET field
            ):
                with self.subTest(program=program.hex()):
                    receipt = Result()
                    self.assertTrue(execute(program, verifier, result=C.byref(receipt)))
                    self.assertEqual(receipt.dispatches, 0)
                    self.assertEqual(vm.scan(program), scan)
            self.assertEqual(vm.scan(b"\x00\xd0\x40\x52\x20"), Scan.COMPLETE)
            self.assertEqual(vm.scan(b"\x00\x20\x01\xf0"), Scan.COMPLETE)  # Literal byte
            self.assertEqual(vm.scan(b"\x00\x20\x02\xf0"), Scan.INVALID)
            unfunded = deque_program([], b"\xf0", contribution=0)
            self.assertEqual(vm.scan(unfunded), Scan.SUCCESS)
            self.assertFalse(execute(unfunded, verifier))

        def test_packed_markers_and_operand_boundaries(self):
            from register_encoding import branch

            verifier = Verifier()
            verifier.authenticate = Authenticate(lambda *_: True)
            for dst in range(16):
                for raw in ((0x20 + dst, 0xff), (0xd0 + dst, 0x37), (0xd0 + dst, 0x3f),
                            (0xd0 + dst, 0x4f)):
                    self.assertEqual(vm.scan(bytes((0, *raw))), Scan.SUCCESS)
                for mode in range(5, 16):
                    escape = bytes((0, 0xd0 + dst, mode * 16 + 15))
                    self.assertEqual(vm.scan(escape), Scan.INVALID)
                    self.assertEqual(vm.scan(escape + b"\xf0"), Scan.COMPLETE)

            # Long forms with a short equivalent have known lengths. They
            # may appear in skipped code and must fail when executed.
            for short, long in (
                ("30 0f 00", "30 30 00 01"),
                ("90 62 00", "90 00 00 00"),
                ("a0 80 00", "a0 00 00 00"),
                ("d0 c0", "d0 cf 00"),
                ("e0 80 10 00 00", "e0 00 10 00 00 00"),
                ("70 80 00 00 00", "70 00 00 00 00 00"),
            ):
                prefix = b"\0" + constant(0, b"\0")
                body = bytes.fromhex(long)
                with self.subTest(long=long):
                    self.assertTrue(execute(prefix + bytes.fromhex(short), verifier))
                    self.assertEqual(vm.scan(prefix + body), Scan.COMPLETE)
                    self.assertFalse(execute(prefix + body, verifier))
                    self.assertTrue(execute(prefix + branch(0x10, body), verifier))

        def test_alu_markers_and_partial_boolean_groups(self):
            from register_encoding import branch

            verifier = Verifier()
            verifier.authenticate = Authenticate(lambda *_: True)
            for dst in range(16):
                header = bytes((0, 0x80 + dst))
                self.assertEqual(vm.scan(header), Scan.INVALID)
                self.assertEqual(vm.scan(header + b"\xf8"), Scan.INVALID)
                self.assertEqual(vm.scan(header + b"\xf8\x1f"), Scan.COMPLETE)
                self.assertEqual(vm.scan(header + b"\xf7\xff"), Scan.COMPLETE)
                self.assertEqual(vm.scan(header + b"\xf8\x20"), Scan.SUCCESS)
            # An unassigned whole group authorizes even a failing prefix.
            marker = bytes.fromhex("80 f8 20")
            self.assertTrue(execute(b"\0" + verify(0x10) + branch(0x10, marker), verifier))
            # The same literal hole in either lane fails only on execution.
            for mode in (0, 0x20):
                for bad in range(0x12, 0x18):
                    for a, b in ((0x10, bad), (bad, 0x11)):
                        body = bytes((0x80, 0x40 + a, mode + b))
                        self.assertEqual(vm.scan(b"\0" + body), Scan.COMPLETE)
                        self.assertFalse(execute(b"\0" + body, verifier))
                        self.assertTrue(execute(b"\0" + branch(0x10, body), verifier))

        def test_zero_filled_arrays_on_reused_workspace(self):
            from register_deque import ARRAY_FLAG, BankOp, bank_op, deque_program
            verifier = Verifier()
            verifier.authenticate = Authenticate(lambda *_: True)
            shape = [(2, 2), (522, 2)]
            dirty = (constant(0, b"xy") + bank_op(BankOp.PUSH, 0, 0) * 2
                     + bank_op(BankOp.PUSH, 1, 0) * 2)
            self.assertTrue(execute(deque_program(shape, dirty), verifier))
            arrays = [(ARRAY_FLAG + width, capacity) for width, capacity in shape]
            check = (bank_op(BankOp.READ, 0, 0, 1) + verify_equal(0, bytes(2))
                     + bank_op(BankOp.READ, 1, 0, 0) + verify_equal(0, b""))
            dirty_again = constant(0, b"xy") + bank_op(BankOp.BWRITE, 0, 0, 1) + bank_op(BankOp.BWRITE, 1, 0, 0)
            self.assertTrue(execute(deque_program(arrays, check + dirty_again), verifier))
            self.assertTrue(execute(deque_program(arrays, check), verifier))

        def test_declared_leaf_handles_policy_markers_before_execution(self):
            verifier = Verifier()
            verifier.authenticate = Authenticate(lambda *_: True)
            digest_calls = []

            def digest(_, parts, count, output):
                digest_calls.append(count)
                return python_digest(None, parts, count, output)

            verifier.digest = Digest(digest)
            # A marker anywhere in the program must suppress the earlier HASH.
            prefix = bytes([0]) + hash_segments(0, 32, 0x10)
            receipt = Result()
            for kind in (*range(2, 12), *range(0x0d, 0x16), *range(0x18, 0x24),
                         *range(0x25, 0x2a), 0x2c, 0x2d, 0x2e, 0x30):
                for dst in range(16):
                    marker = bytes((0xb0 + dst, kind))
                    self.assertTrue(execute(prefix + marker, verifier, result=C.byref(receipt)))
                    self.assertEqual(receipt.hash_calls, 0)
            self.assertEqual(digest_calls, [])
            self.assertTrue(execute(prefix, verifier, result=C.byref(receipt)))
            self.assertEqual(receipt.hash_calls, 1)
            # External cells use the portable continuation for every stream.
            self.assertEqual(digest_calls, [] if vm.store else [1])

        def test_chain_and_path_precharge_before_native_callbacks(self):
            calls = []

            def chain(_, prefix, count, state, start, end, width, out):
                calls.append("chain")
                C.memset(out, 0, state.len)
                return True

            def digest(*args):
                calls.append("digest")
                return python_digest(*args)

            verifier = Verifier()
            verifier.authenticate = Authenticate(lambda *_: True)
            verifier.digest = Digest(digest)
            # READ 16 bytes, then CHAIN three rounds. PATH hashes only a leaf.
            chain_program = bytes.fromhex("00 01 10 e2 81 11 04 0f")
            path_program = bytes.fromhex("00 70 20 10 80 1f ff")
            for program, stream, ticks, backend, expected in (
                (chain_program, bytes(16), 8, Chain(chain), ["chain"]),
                (chain_program, bytes(16), 8, Chain(), ["digest"] * 3),
                (path_program, bytes(32), 7, Chain(), ["digest"]),
            ):
                verifier.chain = backend
                wire = (Span * 3)(Span.of(stream), Span.of(program), Span.of(b"\xdb"))
                for funded in (False, True):
                    with self.subTest(program=program.hex(), funded=funded, backend=expected[0]):
                        calls.clear()
                        balance = C.c_uint32(ticks if funded else ticks - 1)
                        result = Result()
                        ok = vm.lib.rs_verify_pooled(vm.workspace, C.byref(verifier), wire, len(wire),
                                                     len(program), C.byref(balance), C.byref(result))
                        self.assertEqual(ok, funded)
                        self.assertEqual(calls, expected if funded else [])
                        self.assertEqual((result.spent, balance.value), (ticks if funded else 0, 0))

        def test_authenticate_precedes_success(self):
            verifier = Verifier()
            calls = []

            def authenticate(_, program, control, annex):
                calls.append((program.bytes(), control.bytes()))
                return authenticated

            verifier.authenticate = Authenticate(authenticate)
            for depth in (0, 1, 128):
                control = b"\xdb" + bytes(32 * depth)
                for authenticated in (False, True):
                    calls.clear()
                    self.assertEqual(execute(b"\x00\xf0", verifier, control), authenticated)
                    self.assertEqual(calls, [(b"\x00\xf0", control)])
            for malformed in (b"", b"\xda", b"\xdb\x00", b"\xdb" + bytes(32 * 129)):
                calls.clear()
                self.assertFalse(execute(b"\x00\xf0", verifier, malformed))
                self.assertEqual(calls, [])

        def test_retired_leaves_rejected_before_authentication(self):
            calls = []

            def authenticate(_, program, control, annex):
                calls.append(control.bytes())
                return True

            verifier = Verifier()
            verifier.authenticate = Authenticate(authenticate)
            # Both programs were valid in the respective retired leaf.
            for control, code in ((b"\xe9", b"\xf0"), (b"\xf7", bytes.fromhex("01 00 00 03 b0 15 11 02"))):
                with self.subTest(control=control):
                    self.assertFalse(execute(code, verifier, control))
                    wire = (Span * 3)(Span.of(b""), Span.of(code), Span.of(control))
                    ticks = C.c_uint32(100)
                    self.assertFalse(vm.lib.rs_verify_pooled(vm.workspace, C.byref(verifier), wire, 3,
                                                             len(code), C.byref(ticks), None))
                    self.assertEqual(ticks.value, 0)
                    self.assertEqual(calls, [])

        def test_declared_deque_example_and_workspace_reuse(self):
            from fips205_spend import make_p2mr_transaction

            program = bytes.fromhex("09 01 02 20 b0 50 "
                                    "60 01 11 5c 00 60 01 12 5c 00 60 01 13 5c 00 "
                                    "b1 80 c1 81 02")
            tx = make_p2mr_transaction(program, leaf_version=register_vm.DEQUE_LEAF_VERSION, sibling_hash=None)
            host = Host(tx.context)
            verifier = Verifier()
            verifier.authenticate = host.callback(Authenticate, host.authenticate)
            verifier.digest = vm.digest or Digest(python_digest)
            result = Result()
            for data, expected in ((b"", (True, 22, 758, 11)), (b"x", (False, 0, 0, 0)),
                                   (b"", (True, 22, 758, 11))):
                wire = (Span * 3)(Span.of(data), Span.of(program), Span.of(tx.control_block))
                ok = vm.verify(verifier, wire, C.byref(result))
                self.assertIsNone(host.error)
                self.assertEqual((ok, result.spent, result.remaining, result.dispatches), expected)

        def test_compact_zstd_physical_input_allowance(self):
            from fips205_spend import make_p2mr_transaction
            from fixtures import load_vector
            from p2mr_transport import decode_program, encode_program
            from register_fips205 import declared_verifier
            from script_vm import witness_size

            vector = load_vector("fips205_fixed_openings.json")
            program = declared_verifier(bytes.fromhex(vector["public_key_hex"]), opening="embedded")
            stream = bytes.fromhex(vector["embedded"])
            tx = make_p2mr_transaction(program, leaf_version=register_vm.DEQUE_LEAF_VERSION)
            item = encode_program(program)
            self.assertIsNotNone(item)
            size = witness_size([stream, item, tx.control_block])
            self.assertLess(len(item), 253)  # The raw length takes a longer CompactSize.
            decoded = Span.of(decode_program(item, size))
            host = Host(tx.context)
            control = Span.of(tx.control_block)
            self.assertFalse(host.authenticate(None, Span.of(item), control, Span()))
            self.assertTrue(host.authenticate(None, decoded, control, Span()))
            reservation = size + 164
            cost = InputCost()
            self.assertEqual(vm.lib.rs_input_cost(size, decoded, C.byref(cost)), 1)
            self.assertEqual((cost.ticks, cost.extra_weight), (4 * reservation, 0))
            wire = (Span * 3)(Span.of(stream), Span.of(item), control)
            public = Result()
            self.assertTrue(vm.spend(host, wire, public, C.byref(decoded)))
            spent = 8318
            self.assertEqual((public.spent, public.remaining), (spent, cost.ticks - spent))

            # Exercise both stores of the singleton kernel independently.
            entries = (ComputeInput * 1)(ComputeInput(size, C.pointer(decoded)))
            block, ticks = C.c_uint32(reservation - 1), C.c_uint32(7)
            self.assertFalse(vm.lib.rs_reserve_transaction(C.byref(block), entries, len(entries), C.byref(ticks)))
            self.assertEqual((block.value, ticks.value), (reservation - 1, 7))
            block.value = reservation
            self.assertTrue(vm.lib.rs_reserve_transaction(C.byref(block), entries, len(entries), C.byref(ticks)))
            self.assertEqual((block.value, ticks.value), (0, 4 * reservation))
            verifier = Verifier()
            verifier.authenticate = host.callback(Authenticate, host.authenticate)
            verifier.sighash = host.callback(Sighash, host.sighash)
            verifier.digest = vm.digest or Digest(python_digest)
            verifier.chain = vm.chain
            items = (Span * 3)(Span.of(stream), decoded, control)
            result = Result()
            self.assertTrue(vm.lib.rs_verify_pooled(vm.workspace, C.byref(verifier), items, 3, len(item),
                                                    C.byref(ticks), C.byref(result)))
            self.assertIsNone(host.error)
            self.assertEqual((result.spent, result.remaining, ticks.value),
                             (spent, 4 * reservation - spent, 4 * reservation - spent))
            items[2] = Span.of(bytes([tx.control_block[0]]) + bytes(32))
            self.assertFalse(vm.lib.rs_verify_pooled(vm.workspace, C.byref(verifier), items, 3, len(item),
                                                     C.byref(ticks), C.byref(result)))
            self.assertEqual((result.spent, result.remaining, ticks.value), (0, 0, 0))

        def test_compact_page_reads(self):
            from basic_zstd import encode_program
            from fips205_spend import make_p2mr_transaction
            from inline_repeat import compact_size
            from p2mr_transport import WHOLE_LIMIT, execution_schedule, resolve_program
            from register_deque import Routine, batch, deque_program
            from register_encoding import branch, program_slice
            from register_fips205 import static_repeat
            from script_vm import witness_size

            annex = b"\x50" + bytes(8192)

            def check(code, *choices):
                tx = make_p2mr_transaction(code, annex, leaf_version=register_vm.DEQUE_LEAF_VERSION)
                # Page-local matches leave every choice available to the VM.
                candidate = encode_program(code)
                offset = 1 + len(compact_size(len(code)))
                for slot, valid in choices:
                    with self.subTest(main=code[-12:].hex(), slot=slot):
                        item = candidate[:offset] + bytes([slot]) + candidate[offset + 1:]
                        items = [b"", item, tx.control_block, annex]
                        size = witness_size(items)
                        decoded = resolve_program(item, tx.control_block, tx.context, size)
                        self.assertEqual(decoded, code)
                        wire = (Span * len(items))(*map(Span.of, items))
                        result = Result(1, 2, 3, 4, 5)
                        accepted = vm.spend(Host(tx.context), wire, result, C.byref(Span.of(decoded)))
                        self.assertEqual(accepted, valid)

                        def reference():
                            return vm.reference(code, [b""], tx.control_block, sighash_context=tx.context,
                                                annex=annex, compute_ticks=4 * (164 + size),
                                                physical_program_bytes=len(item),
                                                schedule=execution_schedule(item, code))

                        if valid:
                            self.assertEqual(result.report(), reference())
                        else:
                            with self.assertRaisesRegex(ScriptFailure, "overwritten page"):
                                reference()
                            self.assertEqual(result.report(), Result().report())

            def ending(main, before):
                # An unused body places MAIN just before the page 64 boundary.
                padding = constant(0, bytes(508)) * 255 + constant(0, bytes(493 - before))
                routines = [Routine(verify(0x11)), Routine(padding)]
                code = deque_program([(1, 1)] * 4, main, routines=routines)
                self.assertEqual(len(code) - len(main), WHOLE_LIMIT - before)
                return code

            # The final operand can evict the PROGRAM source on page zero.
            check(ending(program_slice(0, 0, 5), 3), (0, False), (1, True))

            # A batch reads the terminator after returning from page zero.
            # Only a second visit needs the callee after that eviction.
            record = batch([(0, [])])
            check(ending(static_repeat(1, record), 5), (0, True))
            check(ending(static_repeat(2, record), 5), (0, False), (1, True), (63, False))
            check(ending(batch([(0, []), (0, [])]), 2), (0, False), (1, True))

            # The second indexed read crosses into page 64. The next
            # instruction still needs page zero, even if it skips its arm.
            read = program_slice(0, WHOLE_LIMIT - 1, 1, indexed=True)
            skip = branch(0x10, constant(0, bytes(508)) * 256)
            check(deque_program([], static_repeat(1, read) + skip), (0, True))
            check(deque_program([], static_repeat(2, read) + skip), (0, False), (1, True))

        def test_repeated_verification_with_full_cell_operands(self):
            program = bytes(1) + constant(0, bytes(520)) + policy_op(PolicyOp.EQUAL, 1, 0, 0)
            program += verify(1)
            verifier = Verifier()
            verifier.authenticate = Authenticate(lambda *_: True)
            # The same dispatch in each execution needs both 520-byte operands.
            for _ in range(2):
                self.assertTrue(execute(program, verifier))

        def test_sighash_cache_is_per_flag_and_site(self):

            calls = []

            def sighash(_, flag, site, output):
                calls.append((flag, site))
                C.memset(output, 0, 32)
                return True

            verifier = Verifier()
            verifier.authenticate = Authenticate(lambda *_: True)
            verifier.sighash = Sighash(sighash)
            reads = encode_sighash(0, 0) + encode_sighash(1, 1)
            # A positioned digest must never satisfy a later unpositioned request.
            program = bytes(1) + reads * 2 + encode_sighash(0, 0x40) + encode_sighash(1, 0x41) + reads
            for _ in range(2):
                calls.clear()
                self.assertTrue(execute(program, verifier))
                self.assertEqual(calls, [(0, 0xffffffff), (1, 0xffffffff), (0, 9), (1, 11),
                                         (0, 0xffffffff), (1, 0xffffffff)])

        def test_sighash_rows_reach_registers_and_bank_zero(self):
            from register_deque import BankOp, bank_op, deque_program
            from register_vm import MAX_ITEM, STACK_DEST

            flags = (0, 1, 2, 3, 0x81, 0x82, 0x83)
            calls = []

            def row(flag, site):
                return hashlib.sha256(bytes([flag]) + site.to_bytes(4, "little")).digest()

            def sighash(_, flag, site, output):
                calls.append((flag, site))
                C.memmove(output, row(flag, site), 32)
                return True

            verifier = Verifier()
            verifier.authenticate = Authenticate(lambda *_: True)
            verifier.sighash = Sighash(sighash)
            site = 0xffffffff
            body = b""
            for _ in range(2):
                body += b"".join(encode_sighash(i, flag) for i, flag in enumerate(flags))
                body += b"".join(encode_sighash(STACK_DEST, flag) for flag in flags)
                for i, flag in reversed(list(enumerate(flags))):
                    body += bank_op(BankOp.POP, 0, 7)
                    body += verify_equal(7, i)
                    body += verify_equal(i, row(flag, site))
            program = deque_program([(MAX_ITEM + 32, len(flags))], body)
            self.assertTrue(execute(program, verifier))
            self.assertEqual(calls, [(flag, site) for flag in flags])

        def test_schnorr_failure_cannot_be_negated(self):
            program = bytes(1) + constant(0, (3).to_bytes(66, "big")) + constant(1, bytes(132))
            program += constant(2, bytes(32)) + schnorr_verify(0, 1, 2, expected=False)
            verifier = Verifier()
            verifier.authenticate = Authenticate(lambda *_: True)
            host = Host(None)
            real_schnorr = vm.schnorr or host.callback(Schnorr, host.schnorr)
            calls = []

            def backend_failure(_, curve, key, signature, message, valid):
                calls.append(curve.contents.id)
                valid[0] = False
                return False

            for callback, expected in ((real_schnorr, True), (Schnorr(backend_failure), False),
                                       (real_schnorr, True)):
                verifier.schnorr = callback
                self.assertEqual(execute(program, verifier, annex=b"\x50" + bytes(511)), expected)
            self.assertEqual(calls, [1])
            self.assertIsNone(host.error)

    return unittest.defaultTestLoader.loadTestsFromTestCase(HostContractTests)


def parse_args(description, *, tests=False):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("library", type=Path, help="shared C interpreter library")
    parser.add_argument("--openssl", action="store_true", help="use the linked OpenSSL digest and CHAIN adapter")
    parser.add_argument("--native-curve", action="store_true", help="use the linked native curve adapter")
    parser.add_argument("--prealloc", type=int, default=1000, metavar="N",
                        help="reserve N cells for the bank arena when creating the workspace (default 1000)")
    parser.add_argument("--off-device", action="store_true", help="store large values in a temporary directory")
    parser.add_argument("--require-all", action="store_true", help="fail on skipped conformance cases")
    if tests:
        parser.add_argument("tests", nargs="*", help="optional unittest modules or test names in demo/")
    args = parser.parse_intermixed_args()
    if not 0 <= args.prealloc <= 1000:
        parser.error("--prealloc must be in the range 0..1000")
    return args


def main():
    args = parse_args(__doc__, tests=True)

    def compare_release(*args, sighash_context, **kwargs):
        execute = (check.execute if sighash_context.leaf_version == register_vm.DEQUE_LEAF_VERSION
                   else check.reference)
        return execute(*args, sighash_context=sighash_context, **kwargs)

    with (closing(Differential(args.library, args.openssl, args.native_curve,
                               args.prealloc, args.off_device)) as check,
          patch.object(register_vm, "execute_register", compare_release)):
        # Patch before discovery so signature applications importing the VM
        # entry point also run the same signed witness through the C library.
        loader = unittest.TestLoader()
        if args.tests:
            suite = loader.loadTestsFromNames(args.tests)
        else:
            suite = loader.discover(str(DEMO))
            suite.addTests(loader.loadTestsFromName("conformance_cases"))
        suite.addTests(host_contract_tests(check))
        outcome = unittest.TextTestRunner().run(suite)
    print(f"C/reference executions: {check.accepted} accepted, {check.rejected} rejected.")
    for test, reason in outcome.skipped:
        print(f"Skipped {test.id()}: {reason}", file=sys.stderr)
    return 0 if outcome.wasSuccessful() and not (args.require_all and outcome.skipped) else 1


if __name__ == "__main__":
    sys.exit(main())
