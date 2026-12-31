"""Check transaction, bank and hash operations on both storage backends."""
import argparse
import ctypes as C
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from conformance import (CellStore, Chain, Digest, Host, HostServices, Result, Schnorr, Span,
                         StatusAuthenticate, StatusDomain, StatusSighash, StatusTransaction, file_store,
                         python_digest)
from fips205_adapter import generate_keypair, has_slh_dsa, sign
from fips205_spend import SIBLING_HASH, make_p2mr_transaction
from register_auth import TxInput
from register_deque import ARRAY_FLAG, CURSOR_UNIT, BankOp, Cursor, bank_op, deque_program
from register_encoding import (
    CHAIN_WITNESS, IV_SELECTOR, TxField, branch, chain_byte, constant, hash_segments, join_segments,
    loadpath, sha256stream, specstr, tapbranch, trim, trim_all, txget, verify_equal,
)
from register_fips205 import deque_verifier, emit, static_repeat
from register_policy import PolicyOp, word
from register_vm import DEQUE_LEAF_VERSION, Op, execute_register, hash_widths, policy_op, stack_items
from script_vm import ScriptFailure, tagged_hash

INVALID, VALID, ERROR = range(3)


def check(lib, workspace, program, *, stream=b"", peer=None, bad_reply=None, status=VALID):
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
    ctx = tx.context
    current = TxInput.selected(ctx, ctx.authenticate_leaf(program, tx.control_block), tx.control_block)
    inputs = (current,) if peer is None else (current, peer)
    items = (Span * 3)(Span.of(stream), Span.of(program), Span.of(tx.control_block))
    services = Host(ctx, inputs)
    if bad_reply is None:
        transaction = services.transaction
    else:
        reply = Span.of(bad_reply)

        def transaction(_, field, index, out):
            out[0] = reply
            return VALID

    host = HostServices(None, ctx.version, ctx.lock_time, int.from_bytes(ctx.input_sequence, "little"),
                        services.callback(StatusAuthenticate, services.authenticate),
                        services.callback(StatusSighash, services.sighash),
                        StatusDomain(lambda *_: ERROR), Digest(python_digest), Chain(),
                        Schnorr(lambda *_: False), services.callback(StatusTransaction, transaction))
    result = Result()
    actual = lib.rs_verify_spend(workspace, C.byref(host), items, 3, None, C.byref(result))
    if services.error is not None:
        raise services.error
    assert actual == status, (program.hex(), actual, status)
    if status != VALID:
        assert not any(bytes(result))
    if status == ERROR:
        return
    try:
        expected = execute_register(program, [stream], tx.control_block, sighash_context=ctx,
                                    tx_inputs=inputs)
    except ScriptFailure:
        if status != INVALID:
            raise
    else:
        assert status == VALID and result.report() == expected, (program.hex(), result.report(), expected)
        return expected


def cases(lib, w):
    def run(body, banks=(), **kw):
        return check(lib, w, deque_program(banks, body), **kw)

    # The scanner must advance over these operands even in skipped code.
    for body in (trim_all(0), loadpath(0, 0x10), txget(0, TxField.INPUT_AMOUNT, 0x10),
                 txget(0, TxField.SPENDING_TOTAL), txget(0, TxField.TX_FEE),
                 tapbranch(0, 0, 0, 0x11), sha256stream(0, 0, 0xf0), specstr(0, 16)):
        assert lib.rs_scan_program(w, Span.of(deque_program([], body))) == 1
        run(branch(0x10, body))
        run(branch(0x10, body[:-1]), status=INVALID)
    for body in (b"\xb0\x30\x0f", b"\xb0\x31", specstr(0, 23)):
        assert lib.rs_scan_program(w, Span.of(deque_program([], body))) == 2
        run(body + b"\x52\x20")

    for field in TxField:
        receipt = run(txget(0, field, 0x10 if field.indexed else None))
        assert receipt.budget_spent == 2  # One tick each for entry and dispatch.
    run(txget(0, TxField.OUTPUT_SCRIPT, 0x11), status=INVALID)
    run(txget(0, TxField.INPUT_AMOUNT, 0x10), bad_reply=b"", status=ERROR)
    for field in (TxField.SPENDING_TOTAL, TxField.TX_FEE):
        run(txget(0, field), bad_reply=bytes(7), status=ERROR)
    run(txget(0, TxField.SPENDING_TOTAL) + txget(1, TxField.TX_FEE)
        + policy_op(PolicyOp.SUB, 2, 0, 1) + verify_equal(0, word(100_255))
        + verify_equal(1, word(10_255)) + verify_equal(2, word(90_000)),
        peer=TxInput(bytes(36), bytes(4), 255, b""))
    for length in (31, 129 * 32):
        run(loadpath(0, 0x10), [(32, 128)], bad_reply=bytes(length), status=ERROR)

    # A peer amount is already a word. Carry through the low byte
    # without unpacking it or changing the wire order.
    run(txget(0, TxField.INPUT_AMOUNT, 0x11) + policy_op(PolicyOp.ADD, 0, 0, 0x11)
        + verify_equal(0, bytes.fromhex("0001000000000000")),
        peer=TxInput(bytes(36), bytes(4), 255, b""))

    # An empty script is readable even when the input has no selected path.
    peer = TxInput(bytes(36), bytes(4), 0, b"")
    run(txget(15, TxField.INPUT_SCRIPT, 0x11) + bank_op(BankOp.POP, 0, 0)
        + verify_equal(0, b""), peer=peer)
    run(txget(0, TxField.INPUT_LEAFHASH, 0x11), peer=peer, status=INVALID)
    run(loadpath(0, 0x11), [(32, 128)], peer=peer, status=INVALID)
    for size in (520, 521):
        peer = TxInput(bytes(36), bytes(4), 0, bytes(size))
        receipt = run(txget(1, TxField.INPUT_SCRIPT, 0x11), peer=peer, status=VALID if size == 520 else INVALID)
        if size == 520:
            assert receipt.budget_spent == 2

    # Loading a replacement path must discard even a full scratch bank.
    for depth in (0, 2, 128):
        node = bytes([2]) * 32
        siblings = [bytes([i]) * 32 for i in range(depth)]
        peer = TxInput(bytes(36), bytes(4), 0, b"", node, b"".join(siblings))
        for sibling in siblings:
            node = tagged_hash(b"TapBranch", b"".join(sorted((node, sibling))))
        body = (txget(0, TxField.INPUT_LEAFHASH, 0x11) + loadpath(0, 0x11)
                + bank_op(BankOp.COUNT, 0, 1) + verify_equal(1, word(depth))
                + tapbranch(0, 0, 0, 1) + verify_equal(0, node)
                + bank_op(BankOp.COUNT, 0, 2) + verify_equal(2, word(0)))
        run(body, [(ARRAY_FLAG + 32, 256)], peer=peer)

    # After a partial fold, a shorter replacement preserves the old cursor
    # age. Only moving it back into the new live range permits another read.
    banks = [(CURSOR_UNIT + 32, 128)]
    peer = TxInput(bytes(36), bytes(4), 0, b"", bytes(32), bytes(range(96)))
    replace = (loadpath(0, 0x11) + bank_op(BankOp.READ, 0, 0, Cursor(0, 1))
               + tapbranch(0, 0, 0, 0x11) + loadpath(0, 0x10))
    run(replace + bank_op(BankOp.READ, 0, 0, Cursor(0)), banks, peer=peer, status=INVALID)
    run(replace + bank_op(BankOp.READ, 0, 0, Cursor(0, -1)) + verify_equal(0, SIBLING_HASH), banks, peer=peer)
    for shape in ((32, 127), (31, 128), (552, 128)):
        run(loadpath(0, 0x10), [shape], status=INVALID)
    run(loadpath(0, 0x10) + tapbranch(0, 0x2c, 0, 0x12), [(32, 128)], status=INVALID)

    run(trim(0, 0x10, 0x10) + trim(0, 0x12, 0x13) + bank_op(BankOp.COUNT, 0, 0)
        + verify_equal(0, word(3)) + trim_all(0) + bank_op(BankOp.COUNT, 0, 0)
        + verify_equal(0, word(0)), [(ARRAY_FLAG + 8, 8)])
    run(constant(0, word(2**64-1)) + trim(0, 0x11, 0), [(ARRAY_FLAG + 8, 8)], status=INVALID)
    run(b"\x5f\xc0", status=INVALID)

    # The first chain is zero rounds but still consumes two witness bytes.
    chain = emit(Op.CHAIN, 15, CHAIN_WITNESS, chain_byte(14), 3, hash_widths(1, 2), 1, 0x11)
    body = (constant(14, b"\x03\x02") + static_repeat(2, chain) + join_segments(0, stack_items(2))
            + verify_equal(0, b"ab" + sha256(b"\x01\x02cd").digest()[:2]))
    run(body, stream=b"abcd")
    run(body, stream=b"abc", status=INVALID)
    run(constant(14, b"\x03") + static_repeat(2, chain), stream=b"abcd", status=INVALID)
    run(constant(14, b"\x03") + chain, stream=b"ab", status=INVALID)
    run(emit(Op.CHAIN, 0, CHAIN_WITNESS, 0x11, 1, 0, 0) + verify_equal(0, b"x"), stream=b"x")
    run(emit(Op.CHAIN, 0, CHAIN_WITNESS, 0x11, 1, 0, 0), status=INVALID)
    run(constant(0, b"\x00") + static_repeat(1, emit(Op.CHAIN, 1, 0x11, chain_byte(0), 0, 0, 0))
        + verify_equal(1, b"\x01"))
    # Recycle external-cell scratch after reading the digit from a large register.
    left, right, state = b"a" * 480, b"b" * 480, bytes(range(16))
    chain = emit(Op.CHAIN, 0, CHAIN_WITNESS, chain_byte(14), 2, hash_widths(1, 16), 2, 1, 2)
    run(constant(14, b"\x01" + bytes(519)) + constant(1, left) + constant(2, right)
        + static_repeat(1, chain) + verify_equal(0, sha256(left + right + b"\x01" + state).digest()[:16]),
        stream=state)

    for bad in ("10 00 07 80 00", "10 00 c7 00 05 00 00 00 00 00", "10 1f 01 a0",
                "10 00 c1 a0", "10 01 01 00", "10 00 c8", "10 00 ff"):
        run(branch(0x10, bytes.fromhex(bad)), status=INVALID)
    run(sha256stream(0, 0), status=INVALID)
    run(sha256stream(0, 0x10, width=32), status=INVALID)
    for n in (0, 5, 6, 7, 8, 64):
        selectors = [0x11] * n
        for framed in (False, True):
            prefix = word(1) if framed else b""
            expected = sha256((prefix + b"\x01") * n).digest()[:17]
            run(sha256stream(0, IV_SELECTOR)
                + sha256stream(1, 0, *selectors, width=17, framed=framed) + verify_equal(1, expected)
                + sha256stream(1, IV_SELECTOR, *selectors, width=17, framed=framed) + verify_equal(1, expected))
    pushes = constant(15, b"a") + constant(15, b"")
    fields = word(1) + b"a" + word(0)
    run(pushes + join_segments(1, stack_items(2), framed=True) + verify_equal(1, fields)
        + pushes + sha256stream(1, IV_SELECTOR, stack_items(2), framed=True)
        + sha256stream(1, 1, 0x12, width=32, framed=True)
        + verify_equal(1, sha256(fields + word(1) + b"\x02").digest()))
    run(constant(0, bytes(512)) + join_segments(0, 0, framed=True)
        + hash_segments(0, 32, 0) + verify_equal(0, sha256(word(512) + bytes(512)).digest()))
    run(constant(0, bytes(513)) + join_segments(0, 0, framed=True), status=INVALID)

    for i, tag in enumerate((b"TapLeaf", b"TapBranch", b"TapSighash", b"TapTweak",
                             b"BIP0340/challenge", b"RegisterScript/BIP340SCHNORR/expand"), 17):
        run(specstr(0, i) + constant(15, b"a") + constant(15, b"b")
            + sha256stream(0, 0, stack_items(2), width=32)
            + verify_equal(0, tagged_hash(tag, b"ab")))
    for n in (0, 55, 56, 63, 64, 65, 127, 128, 520):
        prefix = bytes(i % 251 for i in range(n))
        run(specstr(0, 16) + constant(1, prefix) + sha256stream(0, 0, 1)
            + constant(1, bytes(512)) + sha256stream(0, 0, 1, 1, width=32)
            + verify_equal(0, sha256(prefix + bytes(1024)).digest()))
    # A maximum-length state and 64 reads of one external value must fit
    # even on a host that keeps only a small amount of scratch memory.
    data = bytes(i % 251 for i in range(520))
    run(constant(1, data) + hash_segments(0, 32, *([1] * 64))
        + verify_equal(0, sha256(data * 64).digest()))
    run(specstr(0, 16) + constant(1, data[:63]) + sha256stream(0, 0, 1)
        + constant(1, data) + sha256stream(0, 0, *([1] * 64))
        + sha256stream(0, 0, stack_items(64), width=32)
        + verify_equal(0, sha256(data[:63] + data * 64 + bytes(520 * 64)).digest()),
        [(ARRAY_FLAG + 520, 64)])
    run(constant(1, data) + sha256stream(1, IV_SELECTOR, *([1] * 64), width=32, framed=True)
        + verify_equal(1, sha256((word(520) + data) * 64).digest()))
    # Expanded offsets differ from selector offsets after a grouped pop.
    # Read two distinct external cells across that boundary and overwrite the first.
    other = data[::-1]
    transcript = word(len(data)) + data + fields + word(1) + b"\x02" + word(len(other)) + other
    run(constant(1, data) + constant(2, other) + pushes
        + sha256stream(1, IV_SELECTOR, 1, stack_items(2), 0x12, 2, width=32, framed=True)
        + verify_equal(1, sha256(transcript).digest()))
    run(specstr(0, 16) + sha256stream(0, 0, stack_items(64), 0x20),
        [(ARRAY_FLAG + 1, 64)], status=INVALID)
    overflow = bytes(32) + ((1 << 61) - 1).to_bytes(8, "little") + bytes(63)
    run(constant(0, overflow) + sha256stream(1, 0, 0x20, framed=True), status=INVALID)
    for malformed in (overflow, bytes(39), bytes(41)):
        run(constant(0, malformed) + sha256stream(0, 0, 0x10), status=INVALID)


def signed_slh():
    private, public = generate_keypair()
    program = deque_verifier(public)
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
    signature = sign(private, tx.context.digest(program, 0xffffffff))
    return program, signature


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path)
    args = parser.parse_args()
    lib = C.CDLL(str(args.library.resolve()))
    lib.rs_workspace_create_memory.argtypes = [C.c_size_t]
    lib.rs_workspace_create_memory.restype = C.c_void_p
    lib.rs_workspace_create_hash_cells.argtypes = [C.c_size_t, C.POINTER(CellStore)]
    lib.rs_workspace_create_hash_cells.restype = C.c_void_p
    lib.rs_workspace_destroy.argtypes = [C.c_void_p]
    lib.rs_scan_program.argtypes = [C.c_void_p, Span]
    lib.rs_verify_spend.argtypes = [
        C.c_void_p, C.POINTER(HostServices), C.POINTER(Span), C.c_size_t, C.POINTER(Span), C.POINTER(Result)]
    signed = signed_slh() if has_slh_dsa() else None
    if signed is None:
        print("Skipping the signed CHAIN example because OpenSSL lacks SLH-DSA")
    with TemporaryDirectory() as directory:
        store = file_store(Path(directory))
        for workspace in (lib.rs_workspace_create_memory(0), lib.rs_workspace_create_hash_cells(0, C.byref(store))):
            assert workspace
            try:
                cases(lib, workspace)
                if signed is not None:
                    program, stream = signed
                    result = check(lib, workspace, program, stream=stream)
                    assert (len(program), result.decoded_positions) == (167, 392)
                    damaged = stream[:-1] + bytes([stream[-1] ^ 1])
                    check(lib, workspace, program, stream=damaged, status=INVALID)
            finally:
                lib.rs_workspace_destroy(workspace)
    print("C and Python spends agree with resident and external cells.")


if __name__ == "__main__":
    main()
