"""Compile the declared-deque FIPS verifier with independently replaceable CHAIN and PATH."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "demo"))
from register_deque import BankOp, Routine, bank_op, call_routine, deque_program
from register_fips205 import (BYTE_UNITS, INDEX_BY_ITERATION, ITERATION, NEXT_ITEM, Reg,
                              _metadata, byte, emit, static_repeat, zeros)
from register_vm import Op, PolicyOp, STACK_DEST, hash_widths, policy_const, policy_if, policy_op, stack_items


def join(dst, *sources):
    return emit(Op.JOIN, dst, len(sources), *sources)


def digest(dst, width, *sources):
    return emit(Op.HASH, dst, width, len(sources), *sources)


def move(dst, src):
    return policy_op(PolicyOp.MOVE, dst, src)


def compile_program(key, *, lower_chain=False, lower_path=False, midstate=False,
                    semantic_twin=False, chain_strategy="guard", path_strategy="shared"):
    """The twin encodes JOIN and full HASH in place of the equal-length study operations."""
    if chain_strategy not in ("guard", "chunks", "chunks-inline", "tree"):
        raise ValueError("unknown chain strategy")
    if path_strategy not in ("shared", "inline", "shared-table", "inline-table"):
        raise ValueError("unknown path strategy")
    r = Reg
    i = ITERATION
    widths = hash_widths(4, 16)
    routines = []

    def routine(body):
        number = len(routines)
        routines.append(body)
        return call_routine(number)

    # After H_msg, r4 can hold the SHA context. Address prefixes constructed
    # for FINAL omit the common first block. Native PATH requires it in-line.
    def seeded(dst, *sources):
        if midstate:
            if semantic_twin:
                return digest(dst, 16, r.SEED, *sources)
            return emit(8, dst, r.SEED, 16, len(sources), *sources)
        return digest(dst, 16, *sources)

    start = (_metadata(key, True, True, opening="witness")
             + emit(Op.READ, r.R, 16) + emit(Op.SIGHASH, r.SIGHASH, 0)
             + digest(r.INNER, 32, r.R, r.SEED, r.PUBLIC_ROOT, r.HEADER, r.SIGHASH)
             + digest(r.DIGEST, 30, r.R, r.SEED, r.INNER, zeros(4))
             + emit(Op.SLICE, r.TREE, r.DIGEST, 170, 54, 8)
             + emit(Op.SLICE, r.KEYPAIR, r.DIGEST, 231, 9, 4))
    if midstate:
        start += emit(Op.JOIN if semantic_twin else 2, r.SEED, 1, r.PADDED_SEED)

    # The shared step inherits its caller's ordinal and operates on a
    # four-byte Merkle index in r12 and the current node at the top of
    # bank 0. Completed FORS roots stay below the current node.
    if lower_path:
        step = (bank_op(BankOp.POP, 0, r.SIGHASH)
                + emit(Op.READ, r.NODE, 16)
                + emit(Op.SLICE, r.METADATA, r.INDICES, 31, 1, 1)
                + policy_op(PolicyOp.NOT, r.METADATA, r.METADATA)
                + emit(Op.SLICE, r.INDICES, r.INDICES, 0, 31, 4))
        if path_strategy.endswith("-table"):
            start += policy_const(r.HEADER, bytes.fromhex("123456789abc"))
            step += emit(Op.SLICE, r.INNER, INDEX_BY_ITERATION | r.HEADER, 0, 4, 4)
            address = (r.INNER, r.INDICES)
        else:
            step += (policy_op(PolicyOp.ADD, r.INNER, i, byte(1))
                     + emit(Op.JOIN_BITS, r.INNER, r.INNER, r.INDICES, 32, 8))
            address = (r.INNER,)
        step += policy_if(r.METADATA,
                          seeded(STACK_DEST, r.PREFIX, *address, r.SIGHASH, r.NODE),
                          seeded(STACK_DEST, r.PREFIX, *address, r.NODE, r.SIGHASH))
        if path_strategy.startswith("shared"):
            step = routine(step)

    seed = () if midstate else (r.PADDED_SEED,)
    native_path_seed = (r.PADDED_SEED,) if midstate and not lower_path else ()
    start += join(r.PREFIX, *native_path_seed, *seed, byte(0), r.TREE, byte(3), r.KEYPAIR)
    fors_index = (emit(Op.SLICE, r.INDICES, INDEX_BY_ITERATION | r.DIGEST, 0, 12, 2)
                  + emit(Op.JOIN_BITS, r.INDICES, i, r.INDICES, 12, 4))
    if lower_path:
        fors_fold = (emit(Op.READ, r.NODE, 16)
                     + seeded(STACK_DEST, r.PREFIX, zeros(4), r.INDICES, r.NODE)
                     + static_repeat(12, step))
    else:
        fors_fold = emit(Op.PATH, STACK_DEST, r.PREFIX, r.INDICES, 128 + 12, widths, NEXT_ITEM)
    start += (static_repeat(14, fors_index, fors_fold)
              + seeded(r.NODE, *seed, byte(0), r.TREE, byte(4), r.KEYPAIR, zeros(8), stack_items(14)))

    layer = (join(r.ROOTS, *seed, i, r.TREE)
             + emit(Op.DIGITS, r.INDICES, r.NODE, 0, 4, 32)
             + emit(Op.SUM_ABS, r.METADATA, r.INDICES, 15, 2)
             + emit(Op.DIGITS, r.METADATA, r.METADATA, 4, 4, 3)
             + join(r.INDICES, r.INDICES, r.METADATA))
    digit_width = 8 if lower_chain and chain_strategy in ("guard", "tree") else 1
    wots = (emit(Op.SLICE, r.METADATA, BYTE_UNITS | INDEX_BY_ITERATION | r.INDICES, 0, 1, digit_width)
            + emit(Op.READ, r.R, 16))
    lane = (r.ROOTS, byte(0), r.KEYPAIR)
    if not lower_chain:
        prefix = ((r.PADDED_SEED,) if midstate else ()) + lane + (zeros(3), i)
        wots += emit(Op.CHAIN, STACK_DEST, r.R, r.METADATA, 15, widths, len(prefix), *prefix)
    elif chain_strategy in ("guard", "tree"):
        # Preserve the outer lane byte before the round loop takes over i.
        wots += join(r.PREFIX, *lane, zeros(3), i, zeros(3))
        if chain_strategy == "guard":
            test = policy_op(PolicyOp.LT, r.INNER, i, r.METADATA)
            do_hash = seeded(r.R, r.PREFIX, i, r.R)
            wots += static_repeat(15, test, policy_if(r.INNER, b"", do_hash))
        else:
            # The known digit interval halves at each decision. Every hash
            # on the selected path can therefore embed its exact round byte.
            def suffix(lo, hi):
                if lo == hi:
                    return b""
                pivot = (lo + hi + 1) // 2
                finish = b"".join(seeded(r.R, r.PREFIX, byte(j), r.R) for j in range(pivot - 1, hi))
                return (policy_op(PolicyOp.LT, r.INNER, r.METADATA, byte(pivot))
                        + policy_if(r.INNER, suffix(lo, pivot - 1) + finish, suffix(pivot, hi)))

            wots += routine(suffix(0, 15))
        wots += move(STACK_DEST, r.R)
    else:
        # The zero bits of the starting nibble select the 8/4/2/1 groups
        # in 15 - digit. The low 32 bits of r7 are the live round number.
        count_and_hash = (seeded(r.R, *lane, r.SIGHASH, r.R)
                          + policy_op(PolicyOp.ADD, r.SIGHASH, r.SIGHASH, byte(1)))
        if chain_strategy == "chunks":
            count_and_hash = routine(count_and_hash)
        wots += emit(Op.JOIN_BITS, r.SIGHASH, i, r.METADATA, 32, 8)
        for count in (8, 4, 2, 1):
            wots += (policy_op(PolicyOp.AND, r.INNER, r.METADATA, byte(count))
                     + policy_op(PolicyOp.TRUTH, r.INNER, r.INNER)
                     + policy_if(r.INNER, b"", static_repeat(count, count_and_hash)
                                 if count > 1 else count_and_hash))
        wots += move(STACK_DEST, r.R)
    layer += (static_repeat(35, wots)
              + seeded(STACK_DEST if lower_path else r.NODE, r.ROOTS,
                       byte(1), r.KEYPAIR, zeros(8), stack_items(35))
              + join(r.PREFIX, *native_path_seed, r.ROOTS, byte(2), zeros(4)))
    if lower_path:
        layer += move(r.INDICES, r.KEYPAIR) + static_repeat(9, step) + bank_op(BankOp.POP, 0, r.NODE)
    else:
        layer += emit(Op.PATH, r.NODE, r.PREFIX, r.KEYPAIR, 9, widths, r.NODE)
    layer += (emit(Op.SLICE, r.KEYPAIR, r.TREE, 55, 9, 4)
              + emit(Op.SLICE, r.TREE, r.TREE, 0, 55, 8))
    main = start + static_repeat(7, layer) + emit(Op.VERIFY_EQUAL, r.NODE, r.PUBLIC_ROOT)
    return deque_program([(16, 35)], main, routines=map(Routine, routines))
