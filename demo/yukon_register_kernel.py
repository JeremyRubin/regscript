"""Measure one complete WOTS chain from the 2,844-byte SHA-256 KAT in Register Script.

The kernel compares the projected endpoint against the first layer-0 chain
endpoint of the P2MR vector. It isolates the hash recurrence and its radix-35
projection from signature decoding and the remainder of the verifier.
"""

from hashlib import sha256

from compare_fips205 import funding_annex
from fips205_spend import make_p2mr_transaction
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, byte, emit, static_repeat, zeros
from register_policy import PolicyOp
from register_vm import (
    register_witness_for_work, Op, STACK_LEAF_VERSION, execute_register, hash_widths,
    policy_const, policy_if, policy_op,
)
from script_vm import witness_size
from witness_stream import pack_stream


# The 17 consecutive WOTS_STEP requests at 0-based trace offsets 530..546
# of the transaction with sighash 3b613a28cd54c4fe3cc360ee491a1598ffc93657c32507a5a90638f20e47ab13.
FIRST_REQUEST = bytes.fromhex(
    '18d0280012000000cefd600600000000c3a295393f1f3f840dd2d47bca165505'
    '0000000000000000000000000000000002000000000000000000000000000000'
)
ENDPOINT = bytes.fromhex('c86fa6a709a555be4426f425cb36840022')
STEPS = 17


def register_chain(endpoint=ENDPOINT):
    # Hash request fields: 4-byte address, 1-byte step, 11-byte fixed suffix,
    # 16-byte binary field, 16 zero bytes, 1-byte radix digit, 15 zero bytes.
    address, step, suffix, low, digit = range(5)
    digest, value, part, threshold, below, thresholds = range(5, 11)
    buffer, high, last = range(11, 14)
    setup = b''.join((
        emit(Op.READ, address, 4), emit(Op.READ, step, 1), emit(Op.READ, suffix, 11),
        emit(Op.READ, low, 16), emit(Op.READ, digit, 1),
        policy_const(thresholds, b''.join((35 << bit).to_bytes(2, 'little') for bit in reversed(range(8)))),
    ))
    # Since 2^24 = 1 modulo 35, five unsigned little-endian 24-bit limbs
    # and the last byte give a sum at most 5*(2^24-1)+255. Append a
    # zero sign byte before arithmetic on each limb.
    fold_limbs = static_repeat(5,
        emit(Op.SLICE, part, BYTE_UNITS | INDEX_BY_ITERATION | digest, 16, 3, 3),
        emit(Op.JOIN, part, 2, part, byte(0)),
        policy_op(PolicyOp.ADD, value, value, part))
    # Fold the sum once more at bit 12: low12 + mid12 + high3 < 8,196.
    # Script number input is little-endian; SLICE and JOIN_BITS are big-endian.
    fold_sum = b''.join((
        emit(Op.JOIN, buffer, 2, value, zeros(4)),
        emit(Op.SLICE, part, BYTE_UNITS | buffer, 0, 1, 1),
        emit(Op.SLICE, high, buffer, 12, 4, 1),
        emit(Op.JOIN, value, 2, part, high),
        emit(Op.SLICE, part, buffer, 8, 4, 1),
        emit(Op.SLICE, high, buffer, 20, 4, 1),
        emit(Op.JOIN_BITS, part, high, part, 4, 1),
        emit(Op.SLICE, high, buffer, 16, 4, 1),
        emit(Op.JOIN, part, 2, part, high),
        policy_op(PolicyOp.ADD, value, value, part),
        emit(Op.SLICE, last, BYTE_UNITS | buffer, 3, 1, 1),
        policy_op(PolicyOp.ADD, value, value, last),
    ))
    reduce_sum = static_repeat(8,
        emit(Op.SLICE, threshold, BYTE_UNITS | INDEX_BY_ITERATION | thresholds, 0, 2, 2),
        policy_op(PolicyOp.LT, below, value, threshold),
        policy_if(below, b'', policy_op(PolicyOp.SUB, value, value, threshold)))
    rounds = static_repeat(STEPS,
        emit(Op.HASH, digest, 32, 8, address, step, suffix, low, zeros(15), byte(0), digit, zeros(15)),
        emit(Op.SLICE, low, BYTE_UNITS | digest, 0, 15, 15),
        emit(Op.SLICE, part, digest, 125, 3, 1),
        emit(Op.JOIN, low, 2, low, part),
        emit(Op.SLICE, part, BYTE_UNITS | digest, 31, 1, 1),
        emit(Op.JOIN, value, 2, part, byte(0)),
        fold_limbs, fold_sum, reduce_sum,
        emit(Op.JOIN_BITS, digit, zeros(0), value, 8, 1),
        policy_op(PolicyOp.ADD, step, step, byte(1)))
    finish = b''.join((
        emit(Op.JOIN, low, 2, low, digit), emit(Op.VERIFY_EQUAL, low, 255, len(endpoint)) + endpoint,
    ))
    return setup + rounds + finish


def _native_chain():
    # Reference the ordinary CHAIN recurrence with equally many 64-byte
    # preimages and a 16-byte state. It has different inputs and endpoints.
    step = FIRST_REQUEST[4]
    prefix = FIRST_REQUEST[:47]
    state = FIRST_REQUEST[16:32]
    expected = state
    for index in range(step, step + STEPS):
        expected = sha256(prefix + bytes([index]) + expected).digest()[:16]
    code = b''.join((
        emit(Op.READ, 0, 47), emit(Op.READ, 1, 16), emit(Op.READ, 2, 1),
        emit(Op.CHAIN, 1, 1, 2, step + STEPS, hash_widths(1, 16), 1, 0),
        emit(Op.VERIFY_EQUAL, 1, 255, len(expected)) + expected,
    ))
    return code, prefix + state + bytes([step])


def _execute(code, arguments, annex):
    tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION)
    result = execute_register(code, arguments, tx.control_block, sighash_context=tx.context, annex=annex)
    return result, tx.control_block


def measure(code, data):
    arguments = pack_stream(data)
    result, control = _execute(code, arguments, b'\x50' + bytes(32_767))
    items = [*arguments, code, control]
    annex = funding_annex(items, register_witness_for_work(result.budget_spent))
    result, _ = _execute(code, arguments, annex)
    return {
        'script_bytes': len(code), 'unfunded_witness_bytes': witness_size(items),
        'annex_bytes': len(annex) if annex else 0,
        'funded_witness_bytes': witness_size(items + ([annex] if annex else [])),
        'work_units': result.budget_spent, 'dispatches': result.decoded_positions,
        'sha256_calls': result.hash_calls, 'sha256_blocks': result.hash_compression_blocks,
    }


def compare():
    winner_input = FIRST_REQUEST[:32] + FIRST_REQUEST[48:49]
    return {'yukon_wots_step': measure(register_chain(), winner_input),
            'ordinary_chain': measure(*_native_chain())}


if __name__ == '__main__':
    import json
    print(json.dumps(compare(), indent=2))
