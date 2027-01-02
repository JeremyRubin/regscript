"""Run the funded P2 cases after lake build regscript_base (Python 3.14)."""

from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from check_spends import base_request, receipt, signed_sample
from compact_zstd import decode
from curves.fixture_signer import bip340
from fips205_spend import make_p2mr_transaction
from inline_repeat import compact_size
from p2mr_transport import WHOLE_LIMIT, ZSTD, decode_program, encode_program
from policy_spends import transaction
from register_auth import TxInput
from register_deque import Routine, call_routine, deque_program
from register_encoding import (Reduction, TxField, branch, constant, digits, join_segments, load_builtin_curve,
                               loadpath, reduce_bytes, schnorr_verify, sighash, tapbranch, timelock, txget, verify, verify_equal)
from register_fips205 import emit
from register_policy import TimelockMode
from register_validation import RegisterInput, verify_register_transaction
from register_vm import DEQUE_LEAF_VERSION, Op, policy_arg, scan_program
from script_vm import encode_script_num


ANNEX = b"\x50" + bytes(8192)  # Fund the 16x expansion limit.
REJECT = dict(ok=False, successMarker=False, balance=0, spent=0, remaining=0, dispatches=0, hashCalls=0, hashBlocks=0)


def funded(program, stream, *, marker=False):
    """Use the reference VM's exact budget for both presentations of one leaf."""
    tx = make_p2mr_transaction(program, ANNEX, leaf_version=DEQUE_LEAF_VERSION)
    return exact_budget(program, stream, tx, marker=marker)


def exact_budget(program, stream, tx, *, marker=False):
    assert scan_program(program)[2] == marker
    case = receipt("scheduled", signed_sample({}, program, stream, tx, None, allow_no_dispatch=marker))
    request = base_request(case)
    request["ticks"] = case["spent"]
    expected = {key: case[key] for key in ("spent", "dispatches", "hashCalls", "hashBlocks")}
    return request, expected | dict(ok=True, successMarker=marker, balance=0, remaining=0)


def present(request, item):
    stream, _, control, annex = request["witness"]
    return request | {"witness": [stream, item.hex(), control, annex]}


def choose(item, program, slot):
    assert WHOLE_LIMIT < len(program) <= WHOLE_LIMIT + 2048
    prefix = ZSTD + compact_size(len(program))
    assert item.startswith(prefix)
    return prefix + bytes([slot]) + item[len(prefix) + 1:]


def paged_program(main):
    # Routine 0 is on page 0. The unused routine places main on page 64.
    padding = constant(1, bytes(508)) * 255 + constant(1, bytes(493))
    program = deque_program([(1, 1)] * 4, main, routines=[Routine(constant(0, b"")), Routine(padding)])
    assert len(program) == WHOLE_LIMIT + len(main)
    return program


def lock_cases():
    for mode, amount, lock_time, sequence in (
        (TimelockMode.ABS_HEIGHT, 2, 2, 0xfffffffe),
        (TimelockMode.ABS_TIME, 500000001, 500000001, 0xfffffffe),
        (TimelockMode.REL_BLOCKS, 2, 0, 2),
        (TimelockMode.REL_TIME512, 2, 0, (1 << 22) | 2),
    ):
        body = timelock(mode, 0) + verify(0x11)
        program = deque_program([], constant(0, encode_script_num(amount)) + call_routine(0),
                                routines=[Routine(body)])
        req, expected = exact_budget(program, b"", transaction(program, lock_time, sequence))
        yield mode.name, req, expected
        if lock_time:
            early = req | {"lockTime": lock_time - 1}
        else:
            early = req | {"inputs": [req["inputs"][0] | {"sequence": sequence - 1}]}
        yield mode.name + " below threshold", early, REJECT


def equality_cases():
    for size in (0, 1, 126, 127, 255):
        # A marker in the payload must never terminate the scanner.
        value = bytes([0xf0]) * size
        body = verify_equal(0, value) + verify_equal(0, 0) + verify(0x11)
        program = deque_program([], policy_arg(0) + call_routine(0), routines=[Routine(body)])
        stream = compact_size(size) + value
        request, expected = funded(program, stream)
        yield f"equality literal {size}", request, expected
        if size:
            wrong = (stream[:-1] + b"\x00").hex()
            yield f"equality mismatch {size}", request | {"witness": [wrong, *request["witness"][1:]]}, REJECT


def digit_cases():
    # The high count bit shares the selector byte. Keep all other work fixed.
    stream = b"\x40" + bytes(range(64))
    for count in (1, 32, 33, 64):
        program = deque_program([], policy_arg(0) + digits(1, 0, 0, 8, count) + verify(0x11))
        request, expected = funded(program, stream)
        # The short DIGITS form fits the program into one eight-byte entry unit.
        assert expected["spent"] == 1 + 3 + 8 + count
        yield f"digits count {count}", request, expected
    yield "digits short budget", request | {"ticks": request["ticks"] - 1}, REJECT

    # 3 + 33 * 5 bits exactly fills the source. The first field starts
    # within a byte and later fields straddle byte boundaries.
    value = bytes(range(21))
    bits = int.from_bytes(value, "big")
    fields = bytes((bits >> shift) & 31 for shift in range(160, -1, -5))
    body = digits(1, 2, 3, 5, 33) + verify_equal(1, fields)
    program = deque_program([], policy_arg(2) + call_routine(0), routines=[Routine(body)])
    request, expected = funded(program, compact_size(len(value)) + value)
    yield "digits exact bit extent", request, expected
    short = (compact_size(len(value) - 1) + value[:-1]).hex()
    yield "digits short source", request | {"witness": [short, *request["witness"][1:]]}, REJECT


def reduction_cases():
    n = 520
    stream = compact_size(n) + bytes([255]) * n
    costs = set()
    for mode, total in (
        (Reduction.L1, n * 255),
        (Reduction.L0, n),
        (Reduction.L2SQ, n * 255**2),
        (Reduction.LINF, 255),
        (Reduction.DOT, n * 255**2),
        (Reduction.HAMMING, n * 8),
    ):
        # DOT reads the input register twice. Other modes broadcast zero.
        op = reduce_bytes(mode, 1, 0, 0, 4, broadcast=mode != Reduction.DOT)
        body = policy_arg(0) + op + verify_equal(1, total.to_bytes(4, "little")) + verify(0x11)
        request, expected = funded(deque_program([], body), stream)
        costs.add(expected["spent"])
        yield f"reduce {mode.name}", request, expected
    assert len(costs) == 1
    yield "reduce short budget", request | {"ticks": request["ticks"] - 1}, REJECT


def routine_marker_cases():
    # A malformed later routine and main are unreachable even with a
    # nonempty witness stream. All directory entries are still paid for.
    for name, marker in (
        ("header", b"\xf0"),
        ("last unassigned ALU slot", bytes.fromhex("8f ff ff")),
        ("first unassigned ALU slot", bytes.fromhex("80 f8 20")),
        ("retired MOVE", bytes.fromhex("b0 15")),
        ("retired EQUAL", bytes.fromhex("bf 02")),
        ("retired ADD", bytes.fromhex("b1 04")),
        ("retired XOR", bytes.fromhex("b2 25")),
        ("control 5a", b"\x5a"),
        ("control 5b", b"\x5b"),
        ("policy", bytes.fromhex("b003")),
        ("reserved broadcast REDUCE", bytes.fromhex("a000ff30")),
        ("reserved vector REDUCE", bytes.fromhex("af00ffff")),
        ("unassigned SPECSTR", bytes.fromhex("d037")),
        ("branch", branch(0, b"\xf0", b"\xb0")),
        ("repeat", bytes.fromhex("5000038ff820")),
    ):
        routines = [constant(0, b"\xf0"), b"", marker, b"\xb0"]
        program = deque_program([], b"\xb0", routines=map(Routine, routines))
        request, expected = funded(program, b"\x01", marker=True)
        assert expected["spent"] == (len(program) + 7) // 8 + len(routines)
        assert expected["dispatches"] == 0
        yield f"routine marker {name}", request, expected
    yield "routine marker short budget", request | {"ticks": request["ticks"] - 1}, REJECT


def txget_cases():
    for name, header, marker in (
        ("assigned", txget(0, TxField.VERSION), False),
        ("spending total", txget(0, TxField.SPENDING_TOTAL), False),
        ("transaction fee", txget(0, TxField.TX_FEE), False),
        ("unassigned", bytes.fromhex("d04f"), True),
    ):
        program = deque_program([], header + policy_arg(1) + verify(1))
        request, expected = funded(program, b"\x08" + (1).to_bytes(8, "little"), marker=marker)
        yield f"{name} TXGET", request, expected
        false_stream = (b"\x08" + bytes(8)).hex()
        failed = request | dict(witness=[false_stream, *request["witness"][1:]])
        yield f"{name} TXGET before failing VERIFY", failed, expected if marker else REJECT

    path = (txget(0, TxField.INPUT_LEAFHASH, 0x10) + loadpath(0, 0x10) + tapbranch(1, 0, 0, 0x11)
            + constant(2, b"\x52\x20") + join_segments(2, 2, 1)
            + txget(3, TxField.INPUT_SCRIPT, 0x10) + verify_equal(2, 3))
    request, expected = funded(deque_program([(32, 128)], path), b"")
    yield "current authenticated path", request, expected


def documented_input():
    """Exercise the published bytecode and its commitment after wire changes."""
    readme = Path(__file__).with_name("README.md").read_text()
    example = readme.split("### Run RegScript Base\n", 1)[1].split("```json\n", 1)[1]
    return json.loads(example.split("```", 1)[0])


def cases():
    example = documented_input()
    yield "documented seven-byte check", example, dict(ok=True, successMarker=False, balance=995,
        spent=5, remaining=995, dispatches=2, hashCalls=0, hashBlocks=0)
    stream, *tail = example["witness"]
    yield "documented check with wrong byte", example | dict(witness=["00" + stream[2:], *tail]), REJECT
    yield from txget_cases()
    yield from routine_marker_cases()
    yield from reduction_cases()
    yield from digit_cases()
    yield from equality_cases()
    yield from lock_cases()

    # With no routines, four banks give a raw header equal to the Zstd tag.
    tagged = deque_program([(1, 1)] * 4, verify(0x11))
    assert tagged.startswith(ZSTD)
    raw, expected = funded(tagged, b"")
    yield "tagged raw program", raw, expected

    program = paged_program(policy_arg(0) + branch(0, call_routine(0)))
    item = encode_program(program)
    keep = choose(item, program, 1)
    evict = choose(item, program, 0)
    # Both schedules pass every match check and deliver identical bytes.
    for encoded in (keep, evict):
        assert decode_program(encoded, len(encoded) + len(ANNEX)) == program

    call, ok = funded(program, b"\x08" + (1).to_bytes(8, "little"))
    skip, skipped = funded(program, b"\x08" + bytes(8))
    yield "raw call", call, ok
    yield "scheduled call", present(call, keep), ok
    yield "expired callee", present(call, evict), REJECT
    yield "untaken call", present(skip, evict), skipped
    yield "short budget", present(call, keep) | {"ticks": call["ticks"] - 1}, REJECT
    without_annex = present(call, keep)["witness"][:-1]
    yield "expansion bound", call | {"witness": without_annex}, REJECT

    # Change a literal in the unused routine, keeping the original funding.
    # Even a well-formed replacement with a skipped call must authenticate.
    changed = program[:32] + bytes([program[32] ^ 1]) + program[33:]
    other = encode_program(changed)
    assert decode_program(other, len(other) + len(ANNEX)) == changed
    yield "uncommitted literal", present(skip, other), REJECT

    # Structural SUCCESS omits execution reads, never match validation.
    early = deque_program([], b"\xf0" + b"AB" * 65540)
    request, accepted = funded(early, b"", marker=True)
    encoded = encode_program(early)
    assert accepted["dispatches"] == 0
    yield "structural success", present(request, encoded), accepted
    stale = choose(encoded, early, 63)
    assert decode(stale[1:], len(early)) is None
    yield "expired match after success", present(request, stale), REJECT


def transaction_result(left, receipts):
    expected = [dict(spent=r.budget_spent, remaining=r.budget_remaining, dispatches=r.decoded_positions,
                     hashCalls=r.hash_calls, hashBlocks=r.hash_compression_blocks) for r in receipts]
    return dict(ok=True, blockRemaining=left, receipts=expected)


def sibling_cases():
    """Input 0 checks input 1's spent output and input 2's authenticated script path."""
    other = TxInput(bytes(range(32)) + (1).to_bytes(4, "little"), bytes.fromhex("12345678"), 12345, b"\x51")
    leaf = deque_program([], constant(0, bytes(100)))
    peer = make_p2mr_transaction(leaf, leaf_version=DEQUE_LEAF_VERSION)
    fields = ((TxField.INPUT_PREVOUT, other.prevout), (TxField.INPUT_SEQUENCE, other.sequence),
              (TxField.INPUT_AMOUNT, other.amount.to_bytes(8, "little")), (TxField.INPUT_SCRIPT, other.script))
    reads = b"".join(txget(0, field, 0x11) + verify_equal(0, value) for field, value in fields)
    path = (txget(0, TxField.INPUT_LEAFHASH, 0x12) + loadpath(0, 0x12)
            + tapbranch(1, 0, 0, 0x11) + verify_equal(1, peer.output_program))
    # The two register inputs spend 100,000 sats each. The unrelated
    # input contributes to both cached totals as well.
    total = 2 * peer.context.input_amount + other.amount
    totals = (txget(0, TxField.SPENDING_TOTAL) + verify_equal(0, total.to_bytes(8, "little"))
              + txget(0, TxField.TX_FEE) + verify_equal(0, (total - 90000).to_bytes(8, "little")))
    program = deque_program([(32, 128)], reads + totals + path)
    current = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
    first = RegisterInput(current.context, (b"", program, current.control_block))
    last = RegisterInput(replace(peer.context, input_index=2, input_outpoint=bytes(range(32)) + (2).to_bytes(4, "little")),
                         (b"", encode_program(leaf), peer.control_block))
    expected = transaction_result(*verify_register_transaction([first, 1, last], 10000, other_inputs={1: other}))

    def entry(spend):
        register = isinstance(spend, RegisterInput)
        if register:
            ctx = spend.context
            spent = TxInput(ctx.input_outpoint, ctx.input_sequence, ctx.input_amount, ctx.input_scriptpubkey)
        else:
            spent = spend
        return dict(txid=spent.prevout[:32].hex(), index=int.from_bytes(spent.prevout[32:], "little"),
                    sequence=int.from_bytes(spent.sequence, "little"), regscript=register,
                    spent=dict(amount=spent.amount, script=spent.script.hex()),
                    witness=[x.hex() for x in spend.witness] if register else [])

    a, b, c = map(entry, (first, other, last))
    request = dict(version=2, lockTime=0, inputs=[a, b, c], outputs=[dict(amount=90000, script="51")],
                   blockRemaining=10000)
    yield "indexed fields, empty sibling stack and compressed peer path", request, expected
    yield "missing sibling stack during TXGET", request | dict(inputs=[a, b | dict(witness=None), c]), dict(ok=False)
    yield "changed transaction fee", request | dict(outputs=[dict(amount=89999, script="51")]), dict(ok=False)
    yield "wrong sibling sequence", request | dict(inputs=[a, b | dict(sequence=1), c]), dict(ok=False)
    yield "unclassified path", request | dict(inputs=[a, b, c | dict(regscript=False)]), dict(ok=False)
    invalid = c | dict(witness=[*c["witness"][:2], "db"])
    yield "uncommitted peer path", request | dict(inputs=[a, b, invalid]), dict(ok=False)


def transaction_cases():
    """A one-CU declaration, a serialized empty sibling and a signed P2 input."""
    example = documented_input()
    example["blockRemaining"] = example.pop("ticks")
    example["inputs"][example.pop("inputIndex")].update(regscript=True, witness=example.pop("witness"))
    yield "documented transaction", example, dict(ok=True, blockRemaining=812, receipts=[
        dict(spent=5, remaining=747, dispatches=2, hashCalls=0, hashBlocks=0)])
    yield from sibling_cases()
    secret = (1).to_bytes(32, "big")
    main = (call_routine(0) + load_builtin_curve(0)
            + constant(0, bip340.pubkey_gen(secret)) + emit(Op.READ, 1, 64)
            + sighash(2, 0) + schnorr_verify(0, 1, 2))
    program = paged_program(main)
    item = choose(encode_program(program), program, 1)
    small = deque_program([], b"", contribution=1)
    first = make_p2mr_transaction(small, leaf_version=DEQUE_LEAF_VERSION)
    last = make_p2mr_transaction(program, ANNEX, leaf_version=DEQUE_LEAF_VERSION)
    ctx = last.context
    scripts = [first.context.input_scriptpubkey, b"\x51", ctx.input_scriptpubkey]
    txid = ctx.input_outpoint[:32]
    inputs = [dict(txid=txid.hex(), index=i, sequence=int.from_bytes(ctx.input_sequence, "little"),
                   spent=dict(amount=ctx.input_amount, script=script.hex()),
                   regscript=i != 1, witness=[]) for i, script in enumerate(scripts)]
    # Both participating inputs have the same transaction preimages.
    prevouts = [txid + i.to_bytes(4, "little") for i in range(3)]
    shared = dict(sha_prevouts=sha256(b"".join(prevouts)).digest(),
                  sha_amounts=sha256(ctx.input_amount.to_bytes(8, "little") * 3).digest(),
                  sha_sequences=sha256(ctx.input_sequence * 3).digest(),
                  sha_scriptpubkeys=sha256(b"".join(compact_size(len(s)) + s for s in scripts)).digest())
    context = replace(ctx, input_index=2, input_outpoint=prevouts[2], sha_single_output=None, **shared)
    signature = bip340.schnorr_sign(context.digest(program, 0xffffffff), secret, bytes(32))
    first_input = RegisterInput(replace(first.context, **shared), (b"", small, first.control_block))
    signed = RegisterInput(context, (signature, item, last.control_block, ANNEX))
    inputs[0]["witness"] = [x.hex() for x in first_input.witness]
    inputs[2]["witness"] = [x.hex() for x in signed.witness]
    left, receipts = verify_register_transaction([first_input, 1, signed], 10000)
    request = dict(version=2, lockTime=0, inputs=inputs, outputs=[dict(amount=90000, script="51")],
                   blockRemaining=10000)
    ok = transaction_result(left, receipts)
    yield "independent input allowances", request, ok

    def schedule(slot):
        changed = replace(signed, witness=(signature, choose(item, program, slot), last.control_block, ANNEX))
        final = inputs[2] | dict(witness=[x.hex() for x in changed.witness])
        return changed, request | dict(inputs=[*inputs[:2], final])

    alternative, same_leaf = schedule(2)
    assert verify_register_transaction([first_input, 1, alternative], 10000) == (left, receipts)
    yield "same signature with a different tape", same_leaf, ok
    reject = dict(ok=False)
    yield "short block", request | dict(blockRemaining=10000-left-1), reject
    changed = inputs[1] | dict(spent=inputs[1]["spent"] | dict(amount=ctx.input_amount+1))
    yield "changed sibling amount", request | dict(inputs=[inputs[0], changed, inputs[2]]), reject
    yield "late stale read", schedule(0)[1], reject
    missing = inputs[1] | dict(witness=None)
    yield "missing sibling stack", request | dict(inputs=[inputs[0], missing, inputs[2]]), reject


def compare(cases, *args):
    checks = list(cases)
    runner = Path(__file__).resolve().parent / ".lake/build/bin/regscript_base"
    result = subprocess.run([runner, *args], check=True, text=True, stdout=subprocess.PIPE,
                            input="".join(json.dumps(req) + "\n" for _, req, _ in checks))
    for (name, _, expected), line in zip(checks, result.stdout.splitlines(), strict=True):
        actual = json.loads(line)
        if actual != expected:
            raise ValueError(f"{name} returned {actual}, expected {expected}")
    mode = args[0].removeprefix("--") if args else "scheduled input"
    print(f"Matched {len(checks)} {mode} results.")


def main():
    compare(cases())
    compare(transaction_cases(), "--transaction")
    controls = list(txget_cases())
    for mode in ("--base", "--nano", "--nano-hash", "--nano-frame"):
        compare(controls, mode)


if __name__ == "__main__":
    main()
