"""Replay a FIPS verifier on a fixed sighash and score its executed work."""

from functools import partial
from hashlib import sha256
from pathlib import Path
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parents[1] / "demo"))
import indexed_hash
import register_vm as vm
from fips205_spend import make_p2mr_transaction
from hash_midstate import Transcript
from register_fips205 import Reg
from script_vm import witness_size


def reference_info(code, twin, stream, digest):
    """The length-matched twin uses a raw prefix for MIDSTATE and full HASH for FINAL."""
    if len(code) != len(twin) or len(digest) != 32:
        raise ValueError("expected equal-size programs and a SHA-256 sighash")
    tx = make_p2mr_transaction(twin, leaf_version=vm.DEQUE_LEAF_VERSION)
    leaf = tx.context.authenticate_leaf(twin, tx.control_block)
    budget = vm.register_work_budget(witness_size([stream, twin, tx.control_block]))
    machine = vm._DequeMachine([stream], tx.context, leaf, None, budget, research=False)
    repeated_blocks = repeated_groups = chain_rounds = 0
    prepared_calls = prepared_blocks = final_calls = final_prefix_blocks = 0
    twin_work_saved = 0
    consume = machine.segments

    def count_chain(prefix, state, start, end, width, size, **kwargs):
        nonlocal repeated_blocks, repeated_groups, chain_rounds
        result = indexed_hash.chain(prefix, state, start, end, width, size, **kwargs)
        revisits = max(0, result.calls - 1)
        repeated_blocks += revisits * (sum(map(len, prefix)) // 64)
        repeated_groups += (revisits * len(prefix) + 7) // 8
        chain_rounds += result.calls
        return result

    def count_segments(reader, iteration):
        nonlocal prepared_calls, prepared_blocks, final_calls, final_prefix_blocks, twin_work_saved
        offset = reader.pos  # selector count in the twin
        parts = consume(reader, iteration)
        if code == twin:
            return parts
        op = offset - 1
        if (twin[op:op + 3] == bytes([vm.Op.JOIN << 4 | Reg.SEED, 1, Reg.PADDED_SEED])
                and code[op] == 2 << 4 | Reg.SEED):
            size = len(parts[0])
            assert len(parts) == 1 and size % 64 == 0
            prepared_calls += 1
            prepared_blocks += size // 64
            # JOIN prices the output bytes; MIDSTATE prices the complete
            # blocks and one eight-segment group. Traversal is identical.
            twin_work_saved += (size + 7) // 8 - (size // 64 + 1)
        op = offset - 2
        if (twin[op] >> 4 == vm.Op.HASH and code[op] == 8 << 4 | (twin[op] & 15)
                and twin[offset + 1] == code[op + 1] == Reg.SEED):
            selectors = twin[offset]
            assert twin[op + 1] == code[op + 2] and code[op + 3] + 1 == selectors
            blocks = len(parts[0]) // 64
            assert len(parts[0]) % 64 == 0
            final_calls += 1
            final_prefix_blocks += blocks
            # FINAL reads its context separately, skipping its full prefix,
            # one selector and one expanded segment on each of two passes.
            twin_work_saved += blocks + (selectors % 8 == 1) + 2 * (len(parts) % 8 == 1)
        return parts

    messages = []
    traced = partial(Transcript, messages)
    with (patch.object(machine.auth, "digest", lambda flag: digest),
          patch.object(machine, "segments", count_segments),
          patch.object(vm, "chain", count_chain),
          patch.object(vm, "sha256", traced), patch.object(indexed_hash, "sha256", traced)):
        machine.execute(twin, tx.control_block)
    assert machine.calls == len(messages) and machine.calls
    assert code == twin or prepared_calls == 1
    transcript = sha256()
    for message in messages:
        transcript.update(len(message).to_bytes(2, "big"))
        transcript.update(message)
    logical_blocks = sum((len(message) + 72) // 64 for message in messages)
    assert machine.blocks == logical_blocks
    release_ticks = budget - machine.budget - twin_work_saved
    entry = (len(code) + 7) // 8
    ticks = entry + release_ticks + repeated_blocks + repeated_groups
    return dict(transcript_sha256=transcript.hexdigest(), hash_calls=machine.calls,
                logical_blocks=logical_blocks, dispatches=machine.dispatched,
                release_ticks=release_ticks, entry_ticks=entry,
                repeated_prefix_blocks=repeated_blocks, repeated_prefix_groups=repeated_groups,
                chain_rounds=chain_rounds, prepared_calls=prepared_calls, final_calls=final_calls,
                implementation_blocks=logical_blocks - repeated_blocks - final_prefix_blocks + prepared_blocks,
                ticks=ticks, single_input_units=(ticks + 3) // 4)
