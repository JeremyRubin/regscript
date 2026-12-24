"""Count normalized operations during one authenticated Python reference replay."""

from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "demo"))
import register_vm as vm


def observed(program, stream, context, control, annex=None):
    """Profile an accepted deque leaf. Hooks are scoped to this single-threaded replay."""
    if context.leaf_version != vm.DEQUE_LEAF_VERSION:
        raise ValueError("expected a declared-deque leaf")

    counts = dict(chain_rounds=0, path_hashes=0, shifted_slots=0, batch_arguments=0)
    remove_slot = vm.DequeBank.remove
    records = vm._call_records

    def count_hashes(operation, field):
        def run(*args, **kwargs):
            result = operation(*args, **kwargs)
            counts[field] += result.calls
            return result
        return run

    def remove(bank, age):
        remove_slot(bank, age)
        counts["shifted_slots"] += age

    def calls(reader, directory, batched, vm=None):
        for number in records(reader, directory, batched, vm):
            if vm is not None:
                counts["batch_arguments"] += directory.arities[number]
            yield number

    with (patch.object(vm, "chain", count_hashes(vm.chain, "chain_rounds")),
          patch.object(vm, "merkle_path", count_hashes(vm.merkle_path, "path_hashes")),
          patch.object(vm.DequeBank, "remove", remove),
          patch.object(vm, "_call_records", calls)):
        result = vm.execute_register(program, [stream], control, sighash_context=context, annex=annex)

    counts["dispatches"] = result.decoded_positions
    counts["total"] = sum(counts.values())
    return counts
