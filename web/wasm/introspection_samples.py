"""Assemble and replay the transaction-bound programs in the introspection guide."""

from hashlib import sha256
from pathlib import Path
import subprocess
from textwrap import indent

from sample_common import branch, signed_sample, spending_tx, txout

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


def tag_prefix(tag):
    return sha256(tag).digest().hex()


def main_source(body):
    return "MAIN {\n" + indent(body.rstrip(), "  ") + "\n}"


def assemble(source):
    """Use the same assembly grammar as the browser editor."""
    compiler = """
        import {readFileSync} from 'node:fs';
        import {assemble} from './editor/assembly.mjs';
        process.stdout.write(assemble(readFileSync(0, 'utf8'), 0xda));
    """
    return subprocess.run(["node", "--input-type=module", "-e", compiler], input=main_source(source).encode(),
                          stdout=subprocess.PIPE, cwd=Path(__file__).resolve().parents[1], check=True).stdout


READ_INPUT = """\
# Read the wire outpoint, LE64 value, length-prefixed P2MR script and TapLeaf hash.
READ r0 36;
READ r1 8;
READ r2 35;
READ r4 32;
"""

DEDUCT_FEE = f"""\
# Deduct {FEE:,} sats, enforce a positive remainder and serialize the amount as LE64.
CONST r7 0x{FEE.to_bytes(8, 'big').hex()};
BYTEREV r6 r1;
LT r11 r7 r6;
VERIFY r11;
SUB r6 r6 r7;
BYTEREV r6 r6;
"""


def bind_transaction(sequence=SEQUENCE):
    return f"""\
# Rebuild the BIP 341 message for one input at index zero, version 2, locktime 0.
# r5 is SHA256 of the complete output vector. Spend type 2 forbids an annex.
HASH r0 32 r0;
HASH r1 32 r1;
HASH r2 32 r2;
CONST r3 0x{sequence.to_bytes(4, 'little').hex()};
HASH r3 32 r3;
CONST r11 0x{tag_prefix(b'TapSighash')};
CONST r12 0x00000200000000000000;
CONST r13 0xffffffff;
HASH r13 32 r11 r11 r12 r0 r1 r2 r3 r5 b2 z4 r4 b0 r13;
SIGHASH r14 DEFAULT;
VERIFY_EQUAL r14 r13;
"""


TAPBRANCH = f"""\
# TapBranch sorts its children lexicographically. Compare 4-byte chunks
# from the front, zero-extending each to a nonnegative big-endian word.
MOVE r9 z0;
MOVE r10 z0;
REPEAT(0..=7) {{
  IF r9 {{
  }} ELSE {{
    SLICE BYTES[i] r11 r7 0 4 PAD 8;
    SLICE BYTES[i] r12 r8 0 4 PAD 8;
    EQUAL r13 r11 r12;
    IF r13 {{
    }} ELSE {{
      LT r10 r11 r12;
      MOVE r9 b1;
    }}
  }}
}}
CONST r11 0x{tag_prefix(b'TapBranch')};
IF r10 {{
  HASH r7 32 r11 r11 r7 r8;
}} ELSE {{
  HASH r7 32 r11 r11 r8 r7;
}}
"""

INCREMENT = """\
# The successor of a one-byte counter must still fit in one byte.
UNPACK r3 r3 ube;
ADD r3 r3 b1;
PACK r3 r3 ube;
SIZE r12 r3;
NUMEQUAL r13 r12 b1;
VERIFY r13;
"""

P2MR_TXOUT = """\
# Serialize output zero with the computed root and the value after the fee.
CONST r9 0x225220;
HASH r5 32 r6 r9 r7;
"""


def sample(source, program, tx, stream, *, sequence=SEQUENCE, **policy):
    data = signed_sample({}, program, stream, tx, None)
    return dict(data, assembly=main_source(source), policy=dict(fee=FEE, sequence=sequence, **policy))


def input_opening(program, tx):
    ctx = tx.context
    return ctx.input_outpoint + le_amount(ctx.input_amount) + b"\x22" + ctx.input_scriptpubkey + tapleaf(program)


def output_zero(tx):
    stripped = tx.serialize()
    return sha256(sha256(stripped).digest()).digest() + bytes(4)


def vault():
    payout = bip340.pubkey_gen((10).to_bytes(32, "big"))
    cold = bip340.pubkey_gen((11).to_bytes(32, "big"))

    def payout_source(key, sequence=SEQUENCE):
        delay = f"TIMELOCK REL_BLOCKS b{DELAY};\n" if sequence == DELAY else ""
        return (f"CONST r8 0x{key.hex()};\n" + delay + READ_INPUT + DEDUCT_FEE + """\
# The only output pays the key committed in this leaf.
CONST r9 0x225120;
HASH r5 32 r6 r9 r8;
""" + bind_transaction(sequence))

    recovery_source = payout_source(cold)
    recovery = assemble(recovery_source)
    recovery_leaf = tapleaf(recovery)

    withdraw_source = payout_source(payout, DELAY)
    withdraw = assemble(withdraw_source)
    # The first instruction is CONST r8 followed by the 32-byte payout key.
    assert withdraw.startswith(bytes.fromhex("0000b80020") + payout)
    leaf_header = bytes([DEQUE_LEAF_VERSION]) + compact_size(len(withdraw)) + withdraw[:5]
    trigger_source = READ_INPUT + DEDUCT_FEE + f"""\
# Read the chosen payout key and insert it into the delayed leaf template.
READ r10 32;
CONST r11 0x{tag_prefix(b'TapLeaf')};
CONST r12 0x{leaf_header.hex()};
CONST r13 0x{withdraw[37:].hex()};
HASH r7 32 r11 r11 r12 r10 r13;
# Keep the same recovery leaf in the new tree.
CONST r8 0x{recovery_leaf.hex()};
""" + TAPBRANCH + P2MR_TXOUT + bind_transaction() + f"""\
# Require the hot key to authorize the reconstructed transaction.
LOADCURVE secp256k1;
CONST r8 0x{bip340.pubkey_gen(HOT_KEY).hex()};
READ r9 64;
BIP340SCHNORR r10 r8 r9 r14;
VERIFY r10;
"""
    trigger = assemble(trigger_source)
    pending = b"\x52\x20" + branch(tapleaf(withdraw), recovery_leaf)
    trigger_tx = spending_tx(trigger, (recovery_leaf,), FUNDING_OUTPOINT, AMOUNT, txout(AMOUNT - FEE, pending))
    digest = trigger_tx.context.digest(trigger, 0xffffffff)
    signature = bip340.schnorr_sign(digest, HOT_KEY, bytes(32))
    yield "introspection-vault-trigger", sample(
        trigger_source, trigger, trigger_tx,
        input_opening(trigger, trigger_tx) + payout + signature,
        leafPrefix=leaf_header.hex(), leafSuffix=withdraw[37:].hex(), recoveryLeaf=recovery_leaf.hex(),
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


def matt_counter():
    # VERIFY b0 always fails. A following CONST commits to the one-byte state.
    state_program_prefix = bytes.fromhex("0000b01310b00001")
    state_leaf_prefix = bytes([DEQUE_LEAF_VERSION, len(state_program_prefix) + 1]) + state_program_prefix
    hash_state = f"""\
CONST r11 0x{tag_prefix(b'TapLeaf')};
CONST r12 0x{state_leaf_prefix.hex()};
HASH r7 32 r11 r11 r12 r3;
MOVE r8 r4;
"""
    source = """\
READ r0 36;
READ r1 8;
READ r4 32;
READ r3 1;
""" + DEDUCT_FEE + "# Rebuild the spent root from the current counter and this leaf.\n" + hash_state + TAPBRANCH + """\
CONST r9 0x225220;
JOIN r2 r9 r7;
""" + INCREMENT + "# Keep this leaf and commit to the incremented counter.\n" + hash_state + TAPBRANCH + P2MR_TXOUT + bind_transaction()
    program = assemble(source)
    current = b"\x29"
    next_state = tapleaf(state_program_prefix + b"\x2a")
    continuation = b"\x52\x20" + branch(tapleaf(program), next_state)
    tx = spending_tx(program, (tapleaf(state_program_prefix + current),), FUNDING_OUTPOINT, AMOUNT,
                     txout(AMOUNT - FEE, continuation))
    stream = FUNDING_OUTPOINT + le_amount(AMOUNT) + tapleaf(program) + current
    return sample(source, program, tx, stream, stateLeaf=state_leaf_prefix.hex())


def caboose_counter():
    source = """\
# Read the spent output data, this leaf, the parent's input outpoint and its state.
READ r1 8;
READ r2 35;
READ r4 32;
READ r9 36;
READ r3 1;
# Rebuild the stripped parent. Its second output is a zero-value OP_RETURN.
CONST r10 0x0200000001;
CONST r11 0xfdffffff02;
CONST r8 0x0000000000000000036a01;
JOIN r0 r10 r9 b0 r11 r1 r2 r8 r3 z4;
HASH256 r0 r0;
JOIN r0 r0 z4;
""" + DEDUCT_FEE + INCREMENT + """\
# Recreate the same contract script and put the new counter in output one.
HASH r5 32 r6 r2 r8 r3;
""" + bind_transaction()
    program = assemble(source)
    sibling = tapleaf(bytes.fromhex("0000b01310"))  # A second, always-failing leaf.
    contract = b"\x52\x20" + branch(tapleaf(program), sibling)
    parent = spending_tx(program, (sibling,), FUNDING_OUTPOINT, AMOUNT + FEE, txout(AMOUNT, contract),
                         additional_outputs=(txout(0, b"\x6a\x01\x29"),))
    tx = spending_tx(program, (sibling,), output_zero(parent), AMOUNT, txout(AMOUNT - FEE, contract),
                     additional_outputs=(txout(0, b"\x6a\x01\x2a"),))
    stream = le_amount(AMOUNT) + b"\x22" + contract + tapleaf(program) + FUNDING_OUTPOINT + b"\x29"
    return sample(source, program, tx, stream)


def samples():
    yield from vault()
    yield "introspection-matt-counter", matt_counter()
    yield "introspection-caboose-counter", caboose_counter()
