"""Register Script spending policies combining timelocks, WOTS, SLH-DSA and Schnorr."""

from dataclasses import replace
from hashlib import new as new_hash, sha256
import json

import compact_wots as wots
from curves.curve_registry import SECP256K1
from curves.fixture_signer import bip340
import fips205_adapter
from fips205_spend import make_p2mr_transaction
from inline_repeat import compact_size
from register_deque import deque_program
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, LITERAL, byte, emit, stack_program, static_repeat, zeros
from register_policy import TimelockMode
from register_stream import witness_stream as fips_stream
from register_vm import (DEQUE_LEAF_VERSION, Op, PolicyOp, execute_register, policy_arg, policy_const,
                         policy_if, policy_op, timelock)
from script_vm import encode_script_num, serialize_witness


LOAD_SECP256K1 = policy_op(PolicyOp.LOADCURVE, 0, 0, SECP256K1)


def argument(value):
    return compact_size(len(value)) + value


def threshold_2_of_3(public_keys):
    if len(public_keys) != 3 or any(len(key) != 32 for key in public_keys):
        raise ValueError("expected three x-only public keys")
    signature, key, valid, total, digest, omitted = range(6)
    check_supplied = b"".join((
        policy_op(PolicyOp.BIP340SCHNORR, valid, key, signature, digest),
        policy_op(PolicyOp.VERIFY, 0, valid),
        policy_op(PolicyOp.ADD, total, total, byte(1)),
    ))
    return b"".join((
        LOAD_SECP256K1,
        emit(Op.SIGHASH, digest, 0),
        policy_op(PolicyOp.MOVE, total, zeros(8)),
        policy_const(6, b"".join(public_keys)),
        static_repeat(3,
            emit(Op.SLICE, key, BYTE_UNITS | INDEX_BY_ITERATION | 6, 0, 32, 32),
            policy_arg(signature),
            policy_op(PolicyOp.EQUAL, omitted, signature, zeros(0)),
            policy_if(omitted, b"", check_supplied),
        ),
        policy_op(PolicyOp.NUMEQUAL, valid, total, byte(2)),
        policy_op(PolicyOp.VERIFY, 0, valid),
    ))


def recovery_program(key, signer, preimage, mode):
    signer_hash = new_hash("ripemd160", sha256(signer).digest()).digest()
    expected = sha256(preimage).digest()
    selector, value, signature, public_key, valid = range(5)
    schnorr_with_hashlock = b"".join((
        timelock(mode, byte(2)),
        emit(Op.READ, value, 32),
        emit(Op.HASH, value, 32, 1, value),
        emit(Op.VERIFY_EQUAL, value, LITERAL, 32) + expected,
        emit(Op.READ, public_key, 32),
        policy_op(PolicyOp.HASH160, value, public_key),
        emit(Op.VERIFY_EQUAL, value, LITERAL, 20) + signer_hash,
        emit(Op.READ, signature, 64),
        LOAD_SECP256K1,
        emit(Op.SIGHASH, value, 0),
        policy_op(PolicyOp.BIP340SCHNORR, valid, public_key, signature, value),
        policy_op(PolicyOp.VERIFY, 0, valid),
    ))
    immediate_wots = wots.program(key.profile, key.commitment)
    body = policy_arg(selector) + policy_if(selector, immediate_wots, schnorr_with_hashlock)
    return deque_program([(16, 26)], body)


def threshold_program(key, public_keys):
    body = (timelock(TimelockMode.ABS_HEIGHT, byte(1)) + wots.program(key.profile, key.commitment)
            + threshold_2_of_3(public_keys))
    return deque_program([(16, 26)], body)


def fips_program(public, mode, amount):
    prefix = (timelock(mode, byte(amount)) if 1 <= amount < 16
              else policy_const(0, encode_script_num(amount)) + timelock(mode, 0))
    return deque_program([(16, 35)], prefix + stack_program(public, indexed_digits=False))


def transaction(program, lock_time, sequence):
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
    wire = sequence.to_bytes(4, "little")
    return replace(tx, context=replace(tx.context, lock_time=lock_time, input_sequence=wire,
                                       sha_sequences=sha256(wire).digest()))


def spend(program, lock_time, sequence, sign):
    tx = transaction(program, lock_time, sequence)
    stream = sign(tx.context.digest(program, 0xffffffff))
    result = execute_register(program, [stream], tx.control_block, sighash_context=tx.context)
    witness = serialize_witness([stream, program, tx.control_block])
    return dict(program_hex=program.hex(), stream_hex=stream.hex(), lock_time=lock_time, sequence=sequence,
                work=result.budget_spent, witness_bytes=len(witness), witness_sha256=sha256(witness).hexdigest())


def examples():
    private, public = fips205_adapter.generate_keypair()
    for name, mode, lock in (("fips-abs-height", TimelockMode.ABS_HEIGHT, 1),
                             ("fips-abs-time", TimelockMode.ABS_TIME, 1700000000)):
        program = fips_program(public, mode, lock)
        yield name, spend(program, lock, 0xfffffffd,
                          lambda digest: fips_stream(public, fips205_adapter.sign(private, digest)))

    secrets = [i.to_bytes(32, "big") for i in (1, 2, 3)]
    keys = [bip340.pubkey_gen(sk) for sk in secrets]
    key = wots.CompactKey(wots.P2MR_PROFILE)

    def cosign(digest):
        signatures = [bip340.schnorr_sign(digest, sk, bytes(32)) for sk in secrets[1:]]
        return key.public_seed + key.sign_once(digest) + argument(b"") + b"".join(map(argument, signatures))

    yield "wots-2-of-3", spend(threshold_program(key, keys), 1, 0xfffffffd, cosign)
    preimage = bytes(range(32))
    for kind, mode, flag in (("blocks", TimelockMode.REL_BLOCKS, 0),
                             ("time512", TimelockMode.REL_TIME512, 1 << 22)):
        key = wots.CompactKey(wots.P2MR_PROFILE)
        program = recovery_program(key, keys[2], preimage, mode)
        yield "wots-rel-" + kind, spend(program, 0, flag | 1,
                                        lambda d: argument(b"\1") + key.public_seed + key.sign_once(d))
        yield "recovery-rel-" + kind, spend(program, 0, flag | 2,
                lambda d: argument(b"") + preimage + keys[2] + bip340.schnorr_sign(d, secrets[2], bytes(32)))


if __name__ == "__main__":
    print(json.dumps(dict(examples()), indent=2))
