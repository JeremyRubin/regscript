"""Compare live candidate-leaf executions from the demo test suite to the C VM."""

import argparse
from contextlib import closing
import ctypes as C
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
from script_vm import ScriptFailure


class Span(C.Structure):
    _fields_ = [("data", C.c_void_p), ("len", C.c_size_t)]

    @classmethod
    def of(cls, value):
        # The ctypes pointer retains the backing bytes, including embedded NULs.
        return cls(C.cast(C.c_char_p(bytes(value)), C.c_void_p), len(value))

    def bytes(self):
        return C.string_at(self.data, self.len)


class ComputeInput(C.Structure):
    _fields_ = [("physical_witness_bytes", C.c_size_t), ("program", C.POINTER(Span))]


class Curve(C.Structure):
    _fields_ = [("id", C.c_int), ("width", C.c_uint), ("descriptor", Span)]


User = C.c_void_p
Output = C.POINTER(C.c_uint8)
Parts = C.POINTER(Span)
Authenticate = C.CFUNCTYPE(C.c_bool, User, Span, Span, Span)
Sighash = C.CFUNCTYPE(C.c_bool, User, C.c_uint8, C.c_uint32, Output)
Digest = C.CFUNCTYPE(C.c_bool, User, C.c_int, Parts, C.c_size_t, Output)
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


class Verifier(C.Structure):
    _fields_ = [("user", User), ("version", C.c_uint32), ("lock_time", C.c_uint32),
                ("sequence", C.c_uint32), ("authenticate", Authenticate), ("sighash", Sighash),
                ("digest", Digest), ("chain", Chain), ("domain", Domain), ("schnorr", Schnorr),
                ("ancestor_sighash", Sighash)]


class Result(C.Structure):
    _fields_ = [(name, C.c_uint32) for name in
                ("spent", "remaining", "dispatches", "hash_calls", "hash_blocks")]

    def report(self):
        return register_vm.RegisterResult(*(getattr(self, name) for name, _ in self._fields_))


def python_digest(_, kind, parts, count, output):
    digest = hashlib.new(("sha256", "sha1", "ripemd160")[kind])
    for i in range(count):
        digest.update(parts[i].bytes())
    C.memmove(output, digest.digest(), digest.digest_size)
    return True


class Host:
    """Bitcoin transaction and curve services for a single validation."""

    def __init__(self, context):
        self.context = context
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
                return False
        return prototype(checked)

    def authenticate(self, _, program, control, annex):
        if self.context.leaf_version not in register_vm.REGISTER_LEAF_VERSIONS:
            return False
        if self.context.annex != (annex.bytes() or None):
            return False
        self.program = program.bytes()
        self.control = control.bytes()
        try:
            self.leaf = self.context.authenticate_leaf(self.program, self.control)
        except ScriptFailure:
            return False
        return True

    def sighash(self, _, flag, site, output):
        assert self.program is not None
        try:
            result = self.context.digest(self.program, site, flag)
        except ValueError:
            return False
        C.memmove(output, result, 32)
        return True

    def ancestor_sighash(self, _, depth, site, output):
        result = self.context.ancestor_digest(self.leaf, self.control, depth, site)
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
        lib.rs_verify.argtypes = [C.c_void_p, C.POINTER(Verifier), Parts, C.c_size_t, C.POINTER(Result)]
        lib.rs_verify.restype = C.c_bool
        ticks = C.POINTER(C.c_uint32)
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

    def verify(self, verifier, wire, result=None):
        valid = self.lib.rs_verify(self.workspace, C.byref(verifier), wire, len(wire), result)
        error = self.lib.rs_workspace_error(self.workspace)
        if error:
            raise RuntimeError(f"C workspace error {error}")
        return valid

    def execute(self, program, initial_stack, control_block, *, sighash_context, annex=None, research=False,
                compute_ticks=None, physical_program_bytes=None):
        context = sighash_context
        if research:
            return self.reference(program, initial_stack, control_block, sighash_context=context,
                                  annex=annex, research=True)

        items = [*initial_stack, program, control_block]
        if annex is not None:
            items.append(annex)
        wire = (Span * len(items))(*(Span.of(value) for value in items))
        host = Host(context)
        sequence = int.from_bytes(context.input_sequence or b"\xff" * 4, "little")
        verifier = Verifier(None, context.version, context.lock_time, sequence,
                            host.callback(Authenticate, host.authenticate), host.callback(Sighash, host.sighash),
                            self.digest or host.callback(Digest, python_digest), self.chain,
                            self.domain or host.callback(Domain, host.domain),
                            self.schnorr or host.callback(Schnorr, host.schnorr),
                            host.callback(Sighash, host.ancestor_sighash))
        result = Result()
        if compute_ticks is None:
            valid = self.verify(verifier, wire, C.byref(result))
        else:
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
                                      compute_ticks=compute_ticks, physical_program_bytes=physical_program_bytes)
        except ScriptFailure as error:
            if valid:
                raise AssertionError(f"C accepted, reference rejected: {error}") from error
            self.rejected += 1
            raise
        if not valid:
            raise AssertionError(f"C rejected a reference success (expected {expected})")
        if result.report() != expected:
            raise AssertionError(f"C {result.report()} differs from reference {expected}")
        self.accepted += 1
        return result.report()


def host_contract_tests(vm):
    """Check the host/VM failure boundary without invoking the Python VM."""
    from register_policy import PolicyOp
    from register_vm import policy_const, policy_op

    def execute(program, verifier, control=b"\xe9" + bytes(32), annex=None):
        items = [b"", program, control]
        if annex is not None:
            items.append(annex)
        witness = (Span * len(items))(*map(Span.of, items))
        if vm.store is not None and not verifier.digest:
            verifier.digest = vm.digest or Digest(python_digest)
        return vm.verify(verifier, witness)

    class HostContractTests(unittest.TestCase):
        def test_zero_filled_arrays_on_reused_workspace(self):
            from register_deque import ARRAY_FLAG, BankOp, bank_op, deque_program
            from register_fips205 import emit
            from register_vm import Op

            verifier = Verifier()
            verifier.authenticate = Authenticate(lambda *_: True)
            shape = [(2, 2), (522, 2)]
            dirty = (policy_const(0, b"xy") + bank_op(BankOp.PUSH, 0, 0) * 2
                     + bank_op(BankOp.PUSH, 1, 0) * 2)
            self.assertTrue(execute(deque_program(shape, dirty), verifier, control=b"\xdb"))
            arrays = [(ARRAY_FLAG + width, capacity) for width, capacity in shape]
            check = (bank_op(BankOp.READ, 0, 0, 1) + emit(Op.VERIFY_EQUAL, 0, 0xff, 2, 0, 0)
                     + bank_op(BankOp.READ, 1, 0, 0) + emit(Op.VERIFY_EQUAL, 0, 0xff, 0))
            dirty_again = policy_const(0, b"xy") + bank_op(BankOp.BWRITE, 0, 0, 1) + bank_op(BankOp.BWRITE, 1, 0, 0)
            self.assertTrue(execute(deque_program(arrays, check + dirty_again), verifier, control=b"\xdb"))
            self.assertTrue(execute(deque_program(arrays, check), verifier, control=b"\xdb"))

        def test_declared_leaf_handles_policy_markers_before_execution(self):
            verifier = Verifier()
            verifier.authenticate = Authenticate(lambda *_: True)
            digest_calls = []

            def digest(_, kind, parts, count, output):
                digest_calls.append(kind)
                return python_digest(None, kind, parts, count, output)

            verifier.digest = Digest(digest)
            # Empty bank/routine tables, then HASH256 r0 r0. None of its
            # callbacks may run if the scan ends at a marker or invalid opcode.
            prefix = bytes.fromhex("00 00 b0 0e 00")
            for kind in (0x0c, 0x0d, 0x0f, *range(0x16, 0x1b)):
                for dst in range(16):
                    marker = bytes((0xb0 + dst, kind))
                    self.assertTrue(execute(prefix + marker, verifier, control=b"\xdb"))
            self.assertEqual(digest_calls, [])
            self.assertTrue(execute(prefix, verifier, control=b"\xdb"))
            self.assertEqual(digest_calls, [0, 0])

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
            chain_program = bytes.fromhex("00 00 01 10 e2 01 11 04 0f 00")
            path_program = bytes.fromhex("00 00 70 20 10 80 1f ff")
            for program, stream, ticks, backend, expected in (
                (chain_program, bytes(16), 9, Chain(chain), ["chain"]),
                (chain_program, bytes(16), 9, Chain(), ["digest"] * 3),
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
                control = b"\xe9" + bytes(32 * depth)
                for authenticated in (False, True):
                    calls.clear()
                    self.assertEqual(execute(b"\xf0", verifier, control), authenticated)
                    self.assertEqual(calls, [(b"\xf0", control)])
            for malformed in (b"", b"\xe8", b"\xe9\x00", b"\xe9" + bytes(32 * 129)):
                calls.clear()
                self.assertFalse(execute(b"\xf0", verifier, malformed))
                self.assertEqual(calls, [])

        def test_depth_zero_stack_site_receipt(self):
            from fips205_spend import make_p2mr_transaction

            # CSourceProgramReceiptDemo.lean proves these receipts for both ABIs.
            program = bytes.fromhex("00 01 50 03 16 b0 14 11 0c 05 "
                                    "b0 19 00 bf 1a b1 18 20 b0 1b fe 02 c0 ff 02 6e 6f "
                                    "c2 ff 04 00 00 00 17 c1 ff 01 78")
            tx = make_p2mr_transaction(program, leaf_version=register_vm.STACK_LEAF_VERSION,
                                       sibling_hash=None)
            self.assertEqual(tx.control_block, b"\xe9")
            host = Host(tx.context)
            verifier = Verifier()
            verifier.authenticate = host.callback(Authenticate, host.authenticate)
            verifier.digest = vm.digest or Digest(python_digest)
            result = Result()
            for data, expected in ((b"x", (True, 61, 771, 24)), (b"y", (False, 0, 0, 0))):
                wire = (Span * 3)(Span.of(data), Span.of(program), Span.of(tx.control_block))
                accepted = vm.verify(verifier, wire, C.byref(result))
                self.assertIsNone(host.error)
                self.assertEqual((accepted, result.spent, result.remaining, result.dispatches), expected)

        def test_declared_deque_example_and_workspace_reuse(self):
            from fips205_spend import make_p2mr_transaction

            program = bytes.fromhex("01 01 02 01 02 b0 50 "
                                    "b0 15 11 b0 3f 00 b0 15 12 b0 3f 00 b0 15 13 b0 3f 00 "
                                    "b1 80 c1 ff 01 02")
            tx = make_p2mr_transaction(program, leaf_version=register_vm.DEQUE_LEAF_VERSION, sibling_hash=None)
            host = Host(tx.context)
            verifier = Verifier()
            verifier.authenticate = host.callback(Authenticate, host.authenticate)
            verifier.digest = vm.digest or Digest(python_digest)
            result = Result()
            for data, expected in ((b"", (True, 25, 775, 11)), (b"x", (False, 0, 0, 0)),
                                   (b"", (True, 25, 775, 11))):
                wire = (Span * 3)(Span.of(data), Span.of(program), Span.of(tx.control_block))
                ok = vm.verify(verifier, wire, C.byref(result))
                self.assertIsNone(host.error)
                self.assertEqual((ok, result.spent, result.remaining, result.dispatches), expected)

        def test_four_h_to_authenticated_shared_pool(self):
            from fips205_spend import make_p2mr_transaction
            from fixtures import load_vector
            from p2mr_transport import encode_program, parse
            from register_stream import witness_stream
            from script_vm import witness_size
            from test_p2mr_transport import native_decoder

            vector = load_vector("fips205_deque_spend.json")
            program = bytes.fromhex(vector["program_hex"])
            stream = witness_stream(bytes.fromhex(vector["public_key_hex"]),
                                    bytes.fromhex(vector["unpadded"]["signature_hex"]))
            tx = make_p2mr_transaction(program, leaf_version=register_vm.DEQUE_LEAF_VERSION)
            with TemporaryDirectory() as tmp:
                item = encode_program(program, parse.build_parser(tmp))
                size = witness_size([stream, item, tx.control_block])
                decoder = native_decoder(tmp)
                length = C.c_size_t()
                self.assertTrue(decoder.p2mr_4h_size(item, len(item), size, C.byref(length)))
                out = C.create_string_buffer(length.value)
                self.assertTrue(decoder.p2mr_4h_decode(item, len(item), size, out, length))
            decoded = Span(C.cast(out, C.c_void_p), length.value)
            host = Host(tx.context)
            control = Span.of(tx.control_block)
            self.assertFalse(host.authenticate(None, Span.of(item), control, Span()))
            self.assertTrue(host.authenticate(None, decoded, control, Span()))
            entries = (ComputeInput * 1)(ComputeInput(size, C.pointer(decoded)))
            reservation = size + 164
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
                             (8731, 4 * reservation - 8731, 4 * reservation - 8731))
            items[2] = Span.of(bytes([tx.control_block[0]]) + bytes(32))
            self.assertFalse(vm.lib.rs_verify_pooled(vm.workspace, C.byref(verifier), items, 3, len(item),
                                                     C.byref(ticks), C.byref(result)))
            self.assertEqual((result.spent, result.remaining, ticks.value), (0, 0, 0))

        def test_repeated_verification_with_full_cell_operands(self):
            program = policy_const(0, bytes(520)) + policy_op(PolicyOp.EQUAL, 1, 0, 0)
            program += policy_op(PolicyOp.VERIFY, 0, 1)
            verifier = Verifier()
            verifier.authenticate = Authenticate(lambda *_: True)
            # The same dispatch in each execution needs both 520-byte operands.
            for _ in range(2):
                self.assertTrue(execute(program, verifier))

        def test_sighash_cache_is_per_flag_and_site(self):
            from register_fips205 import byte, emit
            from register_vm import Op

            calls = []

            def sighash(_, flag, site, output):
                calls.append((flag, site))
                C.memset(output, 0, 32)
                return True

            verifier = Verifier()
            verifier.authenticate = Authenticate(lambda *_: True)
            verifier.sighash = Sighash(sighash)
            reads = emit(Op.SIGHASH, 0, 0) + emit(Op.SIGHASH, 1, 1)
            program = reads * 2 + policy_op(PolicyOp.SIGSITE, 0, byte(7)) + reads * 2
            for _ in range(2):
                calls.clear()
                self.assertTrue(execute(program, verifier))
                self.assertEqual(calls, [(0, 0xffffffff), (1, 0xffffffff), (0, 7), (1, 7)])

        def test_ancestor_sighash_requires_full_payment_before_callback(self):
            from register_deque import deque_program

            program = deque_program([], policy_op(PolicyOp.SIGHASH_ANCESTOR_DEPTH_N, 0, 128))
            control = b"\xdb" + bytes(4096)
            items = (Span * 3)(*map(Span.of, (b"", program, control)))
            calls = []

            def ancestor(_, depth, site, output):
                calls.append((depth, site))
                C.memset(output, 0, 32)
                return True

            verifier = Verifier()
            verifier.authenticate = Authenticate(lambda *_: True)
            verifier.ancestor_sighash = Sighash(ancestor)
            # One program scan tick, one dispatch, then 25 + 3 * 128.
            for supplied, expected in ((410, False), (411, True)):
                result, ticks = Result(), C.c_uint32(supplied)
                self.assertEqual(vm.lib.rs_verify_pooled(vm.workspace, C.byref(verifier), items, 3,
                                 len(program), C.byref(ticks), C.byref(result)), expected)
                self.assertEqual((ticks.value, result.spent), (0, supplied if expected else 0))
                self.assertEqual(calls, [(128, 0xffffffff)] if expected else [])
            self.assertFalse(execute(program, verifier, control[:-32]))
            self.assertEqual(len(calls), 1)
            verifier.ancestor_sighash = Sighash()
            self.assertFalse(execute(program, verifier, control))

        def test_schnorr_failure_cannot_be_negated(self):
            program = policy_const(0, (3).to_bytes(66, "big")) + policy_const(1, bytes(132))
            program += policy_const(2, bytes(32)) + policy_op(PolicyOp.BIP340SCHNORR, 0, 0, 1, 2)
            program += policy_op(PolicyOp.NOT, 0, 0) + policy_op(PolicyOp.VERIFY, 0, 0)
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path, help="shared C interpreter library")
    parser.add_argument("--openssl", action="store_true", help="use the linked OpenSSL digest and CHAIN adapter")
    parser.add_argument("--native-curve", action="store_true", help="use the linked native curve adapter")
    parser.add_argument("--prealloc", type=int, default=1000, metavar="N",
                        help="reserve N of the 1000 stack cells when creating the workspace (default 1000)")
    parser.add_argument("--off-device", action="store_true", help="store large values in a temporary directory")
    parser.add_argument("tests", nargs="*", help="optional unittest modules or test names in demo/")
    args = parser.parse_intermixed_args()
    if not 0 <= args.prealloc <= 1000:
        parser.error("--prealloc must be in the range 0..1000")
    with (closing(Differential(args.library, args.openssl, args.native_curve,
                               args.prealloc, args.off_device)) as check,
          patch.object(register_vm, "execute_register", check.execute)):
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
    return 0 if outcome.wasSuccessful() else 1


if __name__ == "__main__":
    sys.exit(main())
