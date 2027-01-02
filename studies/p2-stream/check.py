"""Compare the opt-in streaming verifier to the scheduled Python VM."""

import argparse
from contextlib import contextmanager
import ctypes as C
from hashlib import sha256
from pathlib import Path
import random
import sys

if not __debug__:
    sys.exit("These checks require Python assertions. Remove -O and PYTHONOPTIMIZE.")

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "interpreter"))
from conformance import (Digest, Host, HostServices, Parts, Result, Sighash,
                         Span, User, Verifier, python_digest)

import basic_zstd
from compact_zstd import WHOLE_LIMIT, _Page
from fips205_spend import make_p2mr_transaction
from inline_repeat import compact_size
from p2mr_transport import decode_program, encode_program, execution_schedule
from page_schedule import PAGE_BYTES, SLOTS
from register_auth import RegisterAuth
from register_deque import Routine, batch, call_routine, deque_program
from register_encoding import (branch, constant, hash_segments, join_segments, policy_op,
                               program_slice, verify_equal)
from register_vm import (BLOCK_COMPUTE_LIMIT, CODEPOSITION, DEQUE_LEAF_VERSION, PolicyOp,
                         TICKS_PER_CU, execute_register, input_allowance, policy_arg)
from script_vm import ScriptFailure, p2mr_root, witness_size


Authorize = C.CFUNCTYPE(C.c_bool, User, C.c_size_t, Span, Span)


@contextmanager
def verifier(library, *, resident=False):
    lib = C.CDLL(str(library.resolve()))
    lib.rs_workspace_create_memory.argtypes = [C.c_size_t]
    lib.rs_workspace_create_memory.restype = User
    lib.rs_workspace_destroy.argtypes = [User]
    lib.rs_workspace_destroy.restype = None
    lib.rs_workspace_error.argtypes = [User]
    lib.rs_workspace_error.restype = C.c_int
    if resident:
        verify = lib.rs_verify_spend
        verify.argtypes = [User, C.POINTER(HostServices), Parts, C.c_size_t, Parts, C.POINTER(Result)]
        verify.restype = C.c_int
    else:
        verify = lib.rs_p2_verify
        verify.argtypes = [User, C.POINTER(Verifier), Parts, C.c_size_t,
                           C.POINTER(C.c_uint32), C.POINTER(Result), _Page, Authorize]
        verify.restype = C.c_bool
    workspace = lib.rs_workspace_create_memory(1000)
    assert workspace

    def run(*args):
        accepted = verify(workspace, *args)
        assert lib.rs_workspace_error(workspace) == 0
        assert accepted in (0, 1), "resident verification host error"
        return accepted == 1

    try:
        yield run
    finally:
        lib.rs_workspace_destroy(workspace)


def padding(pages=SLOTS, *, noise=True):
    # Keep ordinary fixtures comfortably inside the physical expansion limit.
    rng = random.Random(0)
    return b"".join(constant(3, rng.randbytes(508) if noise and i % 8 == 0
                             else bytes([i % 256]) * 508)
                    for i in range(pages * PAGE_BYTES // 512))


def tapleaf(size):
    tag = sha256(b"TapLeaf").digest()
    return sha256(tag * 2 + bytes([DEQUE_LEAF_VERSION]) + compact_size(size))


class StreamingHost(Host):
    """Check the provisional page stream and gate execution on its commitment."""

    def __init__(self, context, size):
        super().__init__(context)
        self.size = size
        self.hasher = tapleaf(size)
        self.auth = None
        self.offset = 0
        self.authorized = None
        self.sighashes = []

    def page(self, user, offset, data, length):
        assert user == id(self) and self.authorized is None
        assert offset == self.offset
        assert length == min(PAGE_BYTES, self.size - offset)
        self.hasher.update(C.string_at(data, length))
        self.offset += length

    def authorize(self, user, size, control, annex):
        assert user == id(self) and self.authorized is None
        assert size == self.offset == self.size
        assert (annex.bytes() or None) == self.context.annex
        root = p2mr_root(self.hasher.digest(), control.bytes())
        self.authorized = self.context.input_scriptpubkey == b"\x52\x20" + root
        if self.authorized:
            annex_hash = sha256(compact_size(annex.len) + annex.bytes()).digest() if annex.len else None
            self.auth = RegisterAuth(self.context, self.hasher.digest(), annex_hash)
        return self.authorized

    def digest(self, user, *args):
        assert user == id(self) and self.authorized
        return python_digest(user, *args)

    def sighash(self, user, flag, site, out):
        assert user == id(self) and self.authorized
        digest = self.auth.digest(flag, site)
        self.sighashes.append((site, digest))
        C.memmove(out, digest, len(digest))
        return True


def check(run, name, program, item, *, stream=b"", annex=None, bad_control=False,
          failure=None, sites=()):
    tx = make_p2mr_transaction(program, annex, leaf_version=DEQUE_LEAF_VERSION)
    control = tx.control_block
    if bad_control:
        control = control[:-1] + bytes([control[-1] ^ 1])
    items = [stream, item, control]
    if annex is not None:
        items.append(annex)

    # Malformed transports must fail decoding even with ample ticks.
    ticks = TICKS_PER_CU * BLOCK_COMPUTE_LIMIT
    decoded = False
    try:
        output = decode_program(item, witness_size(items))
        assert output == program, name
        decoded = True
        ticks = TICKS_PER_CU * input_allowance(witness_size(items), program)
        expected = execute_register(program, [stream], control, sighash_context=tx.context,
                                    annex=annex, compute_ticks=ticks,
                                    physical_program_bytes=len(item),
                                    schedule=execution_schedule(item, program))
    except ScriptFailure as error:
        assert failure and failure in str(error), (name, str(error))
        expected = None
    else:
        assert failure is None, (name, failure)

    wire = (Span * len(items))(*map(Span.of, items))
    host = StreamingHost(tx.context, len(program))
    v = Verifier(id(host), tx.context.version, tx.context.lock_time,
                 int.from_bytes(tx.context.input_sequence, "little"))
    v.sighash = host.callback(Sighash, host.sighash)
    v.digest = host.callback(Digest, host.digest)
    balance = C.c_uint32(ticks)
    receipt = Result(1, 2, 3, 4, 5)
    ok = run(v, wire, len(items), balance, receipt,
             host.callback(_Page, host.page), host.callback(Authorize, host.authorize))
    if host.error is not None:
        raise host.error
    assert ok == (expected is not None), name
    assert receipt.report() == (expected or Result().report()), name
    assert receipt.remaining == balance.value, name
    assert host.sighashes == [(site, tx.context.digest(program, site)) for site in sites], name
    if failure in ("unknown P2MR", "expansion limit"):
        assert host.offset == 0, name
    if not decoded or failure in ("budget", "undeclared routine"):
        assert host.authorized is None, name
    else:
        # A stale execution read only fails after authentication succeeds.
        assert host.authorized is (not bad_control), name
    print(f"ok  {name}")


def cases(run):
    pad = padding()

    # JOIN peeks through the page cursor. The ALU reads its two decoded
    # selectors from a temporary resident span, independent of that cursor.
    main = (constant(0, b"xy") + join_segments(15, 0) + join_segments(1, 0x80)
            + policy_op(PolicyOp.XOR, 2, 1, 0) + verify_equal(2, bytes(2)))
    code = deque_program([], main + branch(0x10, pad))
    check(run, "scalar JOIN, group pop and packed XOR", code, encode_program(code))

    # The final page replaces the previous page in the middle of the slice.
    # Returning to the IF header still needs page zero.
    start = WHOLE_LIMIT - 4

    def crossing(value):
        return deque_program([], program_slice(0, start, 8) + verify_equal(0, value)
                             + branch(0x10, pad))

    code = crossing(crossing(bytes(8))[start:start + 8])
    item = basic_zstd.encode_program(code)
    tape = 1 + len(compact_size(len(code)))
    good = item[:tape] + bytes([SLOTS - 1]) + item[tape + 1:]
    check(run, "slice across replacement", code, good)
    check(run, "evicted branch header", code, item, failure="overwritten page")
    check(run, "nonzero tape padding", code, item[:tape] + b"\x40" + item[tape + 1:],
          failure="invalid compact Zstd")

    # A loop calls the same body through an alias with its own arguments.
    body = batch([(1, [b"z"]), (1, [b"z"])])
    main = bytes([0x50, 2, len(body)]) + body
    routines = [Routine(verify_equal(0, b"z")), Routine(b"", arity=1), Routine(pad)]
    code = deque_program([], main, routines=routines)
    item = basic_zstd.encode_program(code)
    check(run, "evicted callee", code, item, failure="overwritten page")
    check(run, "batch alias in loop", code, item[:tape] + b"\x01" + item[tape + 1:])

    # Identical tape, different witness. The dead arm cannot cause a read.
    main = policy_arg(0) + policy_op(PolicyOp.SIZE, 1, 0) + branch(1, call_routine(0))
    main += policy_op(PolicyOp.SIZE, 2, 15) + hash_segments(3, 32, 2) + bytes([0xd4, CODEPOSITION])
    code = deque_program([], main, routines=[Routine(pad)])
    item = encode_program(code)
    check(run, "skipped call and SIZE PROGRAM", code, item, stream=b"\0",
          annex=b"\x50abc", sites=(len(code) - 2,))
    check(run, "taken call", code, item, stream=b"\x01x", failure="overwritten page")
    check(run, "authorization denied", code, item, stream=b"\0", bad_control=True,
          failure="commitment mismatch")
    check(run, "wrong selector", code, b"\x03" + item[1:], failure="unknown P2MR")

    code = deque_program([], pad, contribution=1)
    check(run, "insufficient declared budget", code, encode_program(code), failure="budget")

    code = deque_program([], call_routine(0) + pad)
    check(run, "invalid directory reference", code, basic_zstd.encode_program(code),
          failure="undeclared routine")

    code = deque_program([], b"\xf0" + pad)
    item = basic_zstd.encode_program(code)
    check(run, "structural SUCCESS", code, item)
    check(run, "SUCCESS with truncated tail", code, item[:-1], failure="invalid compact Zstd")
    check(run, "SUCCESS with trailing garbage", code, item + b"\0", failure="invalid compact Zstd")
    check(run, "SUCCESS with wrong commitment", code, item, bad_control=True,
          failure="commitment mismatch")
    # A valid annex counts toward physical weight. One byte less is too small.
    code = deque_program([], padding(80, noise=False))
    item = encode_program(code)
    control = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION).control_block
    size = (len(code) + 15) // 16 - witness_size([b"", item, control]) - 3
    annex = b"\x50" + bytes(size - 1)
    check(run, "expansion limit", code, item, annex=annex[:-1], failure="expansion limit")
    check(run, "expansion fits with annex", code, item, annex=annex)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path)
    with verifier(parser.parse_args().library) as run:
        cases(run)
