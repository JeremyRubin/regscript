"""Assemble and replay the transaction-bound programs in the introspection guide."""

from hashlib import sha256
from pathlib import Path
from textwrap import indent

from sample_common import assemble_program, branch, signed_sample, spending_tx, txout

from curves.fixture_signer import bip340
from inline_repeat import compact_size
from p2mr_hybrid_signatures import tapleaf
from register_vm import DEQUE_LEAF_VERSION


FEE = 1_000
DELAY = 6
AMOUNT = 100_000
SEQUENCE = 0xfffffffd
# Fixed funding outpoint in wire order for the published fixtures.
FUNDING_OUTPOINT = bytes.fromhex("b681c239d84d2080cb08d679281b511ed1394e9cb5dd38f579560741e625c0cd") + bytes(4)
# Public fixture key. It represents the hot key that authorizes unvaulting.
HOT_KEY = (9).to_bytes(32, "big")


def le_amount(amount):
    return amount.to_bytes(8, "little")


def main_source(body):
    return "MAIN {\n" + indent(body.rstrip(), "  ") + "\n}"


READ_INPUT = """\
# Read sha_prevouts, the LE64 value, sha_scriptpubkeys and the TapLeaf hash.
READ r0 32;
READ r1 8;
READ r2 32;
READ r4 32;
"""

DEDUCT_FEE = f"""\
# The input and output amounts are already LE64. Require a positive remainder.
CONST r7 0x{FEE.to_bytes(2, 'little').hex()};
UNPACK r7 r7 ule;
LT r11 r7 r1;
VERIFY r11;
SUB r6 r1 r7;
"""


SIGHASH_TAIL = """\
SPECSTR r11 TapSighash;
INVERT r13 z4;
HASH r13 32 r11 r11 z2 b2 z7 r0 r1 r2 r3 r5 b2 z4 r4 b0 r13;
SIGHASH r14 DEFAULT;
VERIFY_EQUAL r14 r13;
"""


def bind_transaction_prefix(sequence=SEQUENCE):
    sequence_hash = (f"HASH r3 32 b{DELAY} z3;" if sequence == DELAY else
                     f"CONST r3 0x{sequence.to_bytes(4, 'little').hex()};\nHASH r3 32 r3;")
    return f"""\
# Rebuild the BIP 341 message for one input at index zero, version 2, locktime 0.
# r0 and r2 are sha_prevouts and sha_scriptpubkeys. The hash of a single
# sequence still binds the input count even when those hashes are supplied.
# r5 is SHA256 of the complete output vector. Spend type 2 forbids an annex.
HASH r1 32 r1;
{sequence_hash}
"""


def bind_transaction(sequence=SEQUENCE):
    return bind_transaction_prefix(sequence) + SIGHASH_TAIL


TAPBRANCH = """\
# Compare hashes lexicographically. In each chunk the first byte is most significant.
NUMEQUAL r9 b1 b1;
REPEAT(0..=3) {
  IF r9 {
    SLICE BYTES[i] r11 r7 0 8;
    SLICE BYTES[i] r12 r8 0 8;
    BYTEREV r11 r11;
    BYTEREV r12 r12;
    LT r10 r11 r12;
    NUMEQUAL r9 r11 r12;
  }
}
SPECSTR r11 TapBranch;
IF r10 {
  HASH r7 32 r11 r11 r7 r8;
} ELSE {
  HASH r7 32 r11 r11 r8 r7;
}
"""

INCREMENT = """\
# The successor of a one-byte counter must still fit in one byte.
UNPACK r3 r3 ule;
ADD r3 r3 b1;
SLICE BYTES r12 r3 1 1;
VERIFY_EQUAL r12 b0;
SLICE BYTES r3 r3 0 1;
"""

P2MR_TXOUT = """\
# Serialize output zero with the computed root and the value after the fee.
CONST r9 0x225220;
HASH r5 32 r6 r9 r7;
"""


def sample(source, program, tx, stream, *, sequence=SEQUENCE, **policy):
    data = signed_sample({}, program, stream, tx, None)
    return dict(data, assembly=source, policy=dict(fee=FEE, sequence=sequence, **policy))


def input_opening(program, tx):
    ctx = tx.context
    return ctx.sha_prevouts + le_amount(ctx.input_amount) + ctx.sha_scriptpubkeys + tapleaf(program)


def output_zero(tx):
    stripped = tx.serialize()
    return sha256(sha256(stripped).digest()).digest() + bytes(4)


def fee_limit():
    key = bip340.pubkey_gen(HOT_KEY)
    source = main_source(f"""\
# Require 100 × fee ≤ total input value. Check both halves of the product.
TXGET r0 SPENDING_TOTAL;
TXGET r1 TX_FEE;
CONST r2 u64le(100);
MUL r2 r3 r1 r2;
VERIFY_EQUAL r3 u64le(0);
LT r2 r0 r2;
NOT r2 r2;
VERIFY r2;
# Require the signer to approve the destinations too.
LOADCURVE secp256k1;
CONST r0 0x{key.hex()};
READ r1 64;
SIGHASH r2 DEFAULT;
BIP340SCHNORRVERIFY 1 r0 r1 r2;
""")
    program = assemble_program(source)
    tx = spending_tx(program, (), FUNDING_OUTPOINT, AMOUNT, txout(AMOUNT - FEE, b"\x51\x20" + key))
    signature = bip340.schnorr_sign(tx.context.digest(program, 0xffffffff), HOT_KEY, bytes(32))
    return sample(source, program, tx, signature)


def quine():
    source = Path(__file__).with_name("quine.reg").read_text()
    program = assemble_program(source)
    script = b"\x52\x20" + tapleaf(program)
    tx = spending_tx(program, (), FUNDING_OUTPOINT, AMOUNT, txout(AMOUNT - FEE, script))
    stream = tx.context.sha_prevouts + le_amount(AMOUNT) + tx.context.sha_scriptpubkeys
    return dict(signed_sample({}, program, stream, tx, None), assembly=source)


def vault():
    payout = bip340.pubkey_gen((10).to_bytes(32, "big"))
    cold = bip340.pubkey_gen((11).to_bytes(32, "big"))

    def payout_source(key, sequence=SEQUENCE):
        delay = f"TIMELOCK REL_BLOCKS b{DELAY};\n" if sequence == DELAY else ""
        return main_source(f"CONST r8 0x{key.hex()};\n" + delay + READ_INPUT + DEDUCT_FEE + """\
# The only output pays the key committed in this leaf.
CONST r9 0x225120;
HASH r5 32 r6 r9 r8;
""" + bind_transaction(sequence))

    recovery_source = payout_source(cold)
    recovery = assemble_program(recovery_source)
    recovery_leaf = tapleaf(recovery)

    withdraw_source = payout_source(payout, DELAY)
    withdraw = assemble_program(withdraw_source)
    # The first instruction is CONST r8 followed by the 32-byte payout key.
    prefix, key, suffix = withdraw.partition(payout)
    assert key == payout and prefix == bytes.fromhex("002820")
    leaf_header = bytes([DEQUE_LEAF_VERSION]) + compact_size(len(withdraw)) + prefix
    trigger_source = main_source(READ_INPUT + DEDUCT_FEE + f"""\
# Read the chosen payout key and insert it into the delayed leaf template.
READ r10 32;
SPECSTR r11 TapLeaf;
CONST r12 0x{leaf_header.hex()};
CONST r13 0x{suffix.hex()};
HASH r7 32 r11 r11 r12 r10 r13;
# Keep the same recovery leaf in the new tree.
CONST r8 0x{recovery_leaf.hex()};
""" + TAPBRANCH + P2MR_TXOUT + bind_transaction() + f"""\
# Require the hot key to authorize the reconstructed transaction.
LOADCURVE secp256k1;
CONST r8 0x{bip340.pubkey_gen(HOT_KEY).hex()};
READ r9 64;
BIP340SCHNORRVERIFY 1 r8 r9 r14;
""")
    trigger = assemble_program(trigger_source)
    pending = b"\x52\x20" + branch(tapleaf(withdraw), recovery_leaf)
    trigger_tx = spending_tx(trigger, (recovery_leaf,), FUNDING_OUTPOINT, AMOUNT, txout(AMOUNT - FEE, pending))
    digest = trigger_tx.context.digest(trigger, 0xffffffff)
    signature = bip340.schnorr_sign(digest, HOT_KEY, bytes(32))
    yield "introspection-vault-trigger", sample(
        trigger_source, trigger, trigger_tx,
        input_opening(trigger, trigger_tx) + payout + signature,
        leafPrefix=leaf_header.hex(), leafSuffix=suffix.hex(), recoveryLeaf=recovery_leaf.hex(),
        hotKey=bip340.pubkey_gen(HOT_KEY).hex(),
    )

    for name, source, program, sibling, key, sequence in (
        ("withdraw", withdraw_source, withdraw, recovery_leaf, payout, DELAY),
        ("recover", recovery_source, recovery, tapleaf(withdraw), cold, SEQUENCE),
    ):
        tx = spending_tx(program, (sibling,), output_zero(trigger_tx), AMOUNT - FEE,
                         txout(AMOUNT - 2 * FEE, b"\x51\x20" + key), sequence=sequence)
        yield "introspection-vault-" + name, sample(source, program, tx, input_opening(program, tx),
                                                     sequence=sequence, payoutKey=key.hex())

    # Construct the same delayed leaf from this trigger's authenticated bytes.
    # Its two shared ranges have no position-dependent instructions.
    opening = READ_INPUT + DEDUCT_FEE
    delay = f"TIMELOCK REL_BLOCKS b{DELAY};\n"
    withdrawal_middle = """\
CONST r9 0x225120;
HASH r5 32 r6 r9 r8;
""" + bind_transaction_prefix(DELAY)
    quine_source = main_source("CODEBLOCK! @opening {\n" + indent(opening.rstrip(), "  ") + "\n}\n" + f"""\
# Read the payout key, then assemble the delayed withdrawal from this program.
READ r10 32;
DEADCODE! @withdraw_delay {{
  {delay.rstrip()}
}}
DEADCODE! @withdraw_middle {{
{indent(withdrawal_middle.rstrip(), '  ')}
}}
SLICE BYTES r3 PROGRAM @withdraw_delay;
SLICE BYTES r5 PROGRAM @opening;
SLICE BYTES r7 PROGRAM @withdraw_middle;
SLICE BYTES r8 PROGRAM @sighash_tail;
CONST r12 0x{leaf_header.hex()};
JOIN r13 r12 r10 r3 r5 r7 r8;
SPECSTR r11 TapLeaf;
HASH r7 32 r11 r11 r13;
# Keep the same recovery leaf in the new tree.
CONST r8 0x{recovery_leaf.hex()};
""" + TAPBRANCH + P2MR_TXOUT + bind_transaction_prefix() +
        "CODEBLOCK! @sighash_tail {\n" + indent(SIGHASH_TAIL.rstrip(), "  ") + "\n}\n" + f"""\
# Require the hot key to authorize the reconstructed transaction.
LOADCURVE secp256k1;
CONST r8 0x{bip340.pubkey_gen(HOT_KEY).hex()};
READ r9 64;
BIP340SCHNORRVERIFY 1 r8 r9 r14;
""")
    quine = assemble_program(quine_source)
    quine_tx = spending_tx(quine, (recovery_leaf,), FUNDING_OUTPOINT, AMOUNT, txout(AMOUNT - FEE, pending))
    digest = quine_tx.context.digest(quine, 0xffffffff)
    signature = bip340.schnorr_sign(digest, HOT_KEY, bytes(32))
    yield "introspection-vault-quine", sample(
        quine_source, quine, quine_tx,
        input_opening(quine, quine_tx) + payout + signature,
        leafPrefix=leaf_header.hex(), leafSuffix=suffix.hex(), recoveryLeaf=recovery_leaf.hex(),
        hotKey=bip340.pubkey_gen(HOT_KEY).hex(),
    )


def matt_counter():
    # VERIFY b0 always fails. A following CONST commits to the one-byte state.
    state_program_prefix = bytes.fromhex("0052102001")
    state_leaf_prefix = bytes([DEQUE_LEAF_VERSION, len(state_program_prefix) + 1]) + state_program_prefix
    hash_state = f"""\
SPECSTR r11 TapLeaf;
CONST r12 0x{state_leaf_prefix.hex()};
HASH r7 32 r11 r11 r12 r3;
MOVE r8 r4;
"""
    state_root = "ROUTINE f0() RETURNS () {\n" + indent((hash_state + TAPBRANCH).rstrip(), "  ") + "\n}\n\n"
    source = state_root + main_source("""\
# Read sha_prevouts, the input amount, this leaf hash and the counter.
READ r0 32;
READ r1 8;
READ r4 32;
READ r3 1;
""" + DEDUCT_FEE + """\
# Rebuild the spent root from the current counter and this leaf.
CALL f0 EXEC CLOBBER;
CONST r9 0x225220;
HASH r2 32 r9 r7;
""" + INCREMENT + """\
# Keep this leaf and commit to the incremented counter.
CALL f0 EXEC CLOBBER;
""" + P2MR_TXOUT + bind_transaction())
    program = assemble_program(source)
    current = b"\x29"
    next_state = tapleaf(state_program_prefix + b"\x2a")
    continuation = b"\x52\x20" + branch(tapleaf(program), next_state)
    tx = spending_tx(program, (tapleaf(state_program_prefix + current),), FUNDING_OUTPOINT, AMOUNT,
                     txout(AMOUNT - FEE, continuation))
    stream = tx.context.sha_prevouts + le_amount(AMOUNT) + tapleaf(program) + current
    return sample(source, program, tx, stream, stateLeaf=state_leaf_prefix.hex())


def caboose_counter():
    source = main_source("""\
# Read the spent output data, this leaf, the parent's input outpoint and its state.
READ r1 8;
READ r2 35;
READ r4 32;
READ r9 36;
READ r3 1;
# Rebuild the stripped parent. Its second output is a zero-value OP_RETURN.
CONST r11 0xfdffffff02;
CONST r8 0x0000000000000000036a01;
JOIN r0 b2 z3 b1 r9 b0 r11 r1 r2 r8 r3 z4;
HASH r0 32 r0;
HASH r0 32 r0;
HASH r0 32 r0 z4;
""" + DEDUCT_FEE + INCREMENT + """\
# Recreate the same contract script and put the new counter in output one.
HASH r5 32 r6 r2 r8 r3;
HASH r2 32 r2;
""" + bind_transaction())
    program = assemble_program(source)
    sibling = tapleaf(bytes.fromhex("005210"))  # A second, always-failing leaf.
    contract = b"\x52\x20" + branch(tapleaf(program), sibling)
    parent = spending_tx(program, (sibling,), FUNDING_OUTPOINT, AMOUNT + FEE, txout(AMOUNT, contract),
                         additional_outputs=(txout(0, b"\x6a\x01\x29"),))
    tx = spending_tx(program, (sibling,), output_zero(parent), AMOUNT, txout(AMOUNT - FEE, contract),
                     additional_outputs=(txout(0, b"\x6a\x01\x2a"),))
    stream = le_amount(AMOUNT) + b"\x22" + contract + tapleaf(program) + FUNDING_OUTPOINT + b"\x29"
    return sample(source, program, tx, stream)


def samples():
    yield "fee-limit", fee_limit()
    yield "quine", quine()
    yield from vault()
    yield "introspection-matt-counter", matt_counter()
    yield "introspection-caboose-counter", caboose_counter()
