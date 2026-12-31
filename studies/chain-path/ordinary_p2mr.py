"""Sign and measure current P2MR controls with ordinary hash loops."""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "demo"), str(ROOT / "web" / "wasm")]

import compact_wots as wots
from compact_fips205 import key_fields
from fips205_adapter import generate_keypair, sign, verify
from fips205_spend import make_p2mr_transaction
from register_stream import witness_stream
from register_validation import RegisterInput, verify_register_transaction
from register_vm import BLOCK_COMPUTE_LIMIT, DEQUE_LEAF_VERSION
from script_vm import ScriptFailure, witness_size
from sample_common import assemble_program


def fips_plain(public):
    """Share the Merkle step between the FORS and XMSS loops."""
    commitment = sha256(b"".join(key_fields(public))).hexdigest()
    return assemble_program(f"""
EMPTY u128 m0[35];
ROUTINE f0() RETURNS () {{
    POP r7 m0;
    READ r13 16;
    SLICE BITS r0 r12 31 1 PAD 8;
    SLICE BITS r12 r12 0 31;
    ADD r1 i b1;
    BYTEREV r1 r1;
    JOIN_BITS r1 r1 r12 32 8;
    IF r0 {{
        HASH push(m0) 16 r11 r1 r13 r7;
    }} ELSE {{
        HASH push(m0) 16 r11 r1 r7 r13;
    }}
}}
MAIN {{
    READ r2 64;
    READ r4 16;
    READ r5 16;
    READ r3 32;
    HASH r1 32 r2 r4 r5 r3;
    VERIFY_EQUAL r1 0x{commitment};
    READ r6 16;
    SIGHASH r7 DEFAULT;
    HASH r1 32 r6 r4 r5 r3 r7;
    HASH r8 30 r6 r4 r1 z4;
    SLICE BITS r9 r8 170 54 PAD 8;
    SLICE BITS r10 r8 231 9 PAD 4;
    JOIN r11 r2 b0 r9 b3 r10;
    REPEAT(0..=13) {{
        SLICE BITS[i] r12 r8 0 12;
        JOIN_BITS r12 i r12 12 4;
        READ r13 16;
        HASH push(m0) 16 r11 z4 r12 r13;
        REPEAT(0..=11) {{ CALL f0 EXEC CLOBBER; }}
    }}
    HASH r13 16 r2 b0 r9 b4 r10 z8 pop(m0):14;
    REPEAT(0..=6) {{
        JOIN r14 r2 i r9;
        DIGITS r12 r13 0 4 32;
        REDUCE L1 r0 r12 15 2;
        BYTEREV r0 r0;
        DIGITS r0 r0 4 4 3;
        JOIN r12 r12 r0;
        REPEAT(0..=34) {{
            SLICE BYTES[i] r0 r12 0 1 PAD 8;
            BYTEREV r0 r0;
            READ r6 16;
            JOIN r11 r14 b0 r10 z3 i z3;
            REPEAT(0..=14) {{
                LT r1 i r0;
                IF r1 {{}} ELSE {{ HASH r6 16 r11 i r6; }}
            }}
            MOVE push(m0) r6;
        }}
        HASH push(m0) 16 r14 b1 r10 z8 pop(m0):35;
        JOIN r11 r14 b2 z4;
        MOVE r12 r10;
        REPEAT(0..=8) {{ CALL f0 EXEC CLOBBER; }}
        POP r13 m0;
        SLICE BITS r10 r9 55 9 PAD 4;
        SLICE BITS r9 r9 0 55 PAD 8;
    }}
    VERIFY_EQUAL r13 r5;
}}
""")


def wots_plain(profile, commitment):
    """Save the lane in the prefix before the inner loop reuses i."""
    params = wots.PROFILES[profile]
    lanes = params.lanes
    end = (1 << params.digit_bits) - 1
    return assemble_program(f"""
{"BUDGET 5000CU;" if profile == 8 else ""}
EMPTY u128 m0[{lanes}];
MAIN {{
    READ r0 16;
    READ r1 16;
    SIGHASH r2 DEFAULT;
    HASH r3 16 b2 b{profile} r0 r1 r2;
    {"DIGITS r3 r3 0 4 32;" if profile == 4 else ""}
    REDUCE L1 r4 r3 0 2;
    VERIFY_EQUAL r4 0x{params.target.to_bytes(2, "little").hex()};
    JOIN r5 b0 b{profile} r0;
    REPEAT(0..={lanes - 1}) {{
        SLICE BYTES[i] r6 r3 0 1 PAD 8;
        BYTEREV r6 r6;
        READ r7 16;
        JOIN r8 r5 i;
        REPEAT(0..={end - 1}) {{
            LT r9 i r6;
            IF r9 {{}} ELSE {{ HASH r7 16 r8 i r7; }}
        }}
        PUSH m0 r7;
    }}
    HASH r7 32 b1 b{profile} r0 pop(m0):{lanes};
    VERIFY_EQUAL r7 0x{commitment.hex()};
}}
""")


def measure(program, tx, stream):
    items = (stream, program, tx.control_block)
    _, (receipt,) = verify_register_transaction([RegisterInput(tx.context, items)], BLOCK_COMPUTE_LIMIT)
    changed = stream[:-1] + bytes([stream[-1] ^ 1])
    try:
        verify_register_transaction([RegisterInput(tx.context, (changed, *items[1:]))], BLOCK_COMPUTE_LIMIT)
    except ScriptFailure:
        pass
    else:
        raise AssertionError("accepted a changed proof")
    return dict(program=len(program), raw_witness=witness_size(items), ticks=receipt.budget_spent)


def controls():
    private, public = generate_keypair()
    program = fips_plain(public)
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
    digest = tx.context.digest(program, 0xffffffff)
    signature = sign(private, digest)
    assert verify(public, digest, signature)
    yield "fips", measure(program, tx, witness_stream(public, signature))

    for profile in (4, 8):
        key = wots.CompactKey(profile)
        program = wots_plain(profile, key.commitment)
        tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
        digest = tx.context.digest(program, 0xffffffff)
        signature = key.sign_once(digest)
        assert wots.verify(profile, key.public_seed, key.commitment, digest, signature)
        stream = wots.witness_stream(profile, key.public_seed, signature)
        yield f"wots-{profile:02x}", measure(program, tx, stream)


if __name__ == "__main__":
    print(json.dumps(dict(controls()), indent=2))
