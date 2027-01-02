"""RegScript transaction accounting for a host that has verified the spent outputs."""

from dataclasses import dataclass

from inline_repeat import MAX_BLOCK_WEIGHT
from page_schedule import PagePlan
from p2mr_transport import WHOLE_LIMIT, execution_schedule, resolve_leaf
from register_auth import TxFields, TxInput
from register_vm import DEQUE_LEAF_VERSION, TICKS_PER_CU, execute_register, input_allowance
from script_vm import ScriptFailure, SighashContext, witness_size


@dataclass(frozen=True)
class RegisterInput:
    """A participating input with its transaction context and physical witness items."""

    context: SighashContext
    witness: tuple[bytes, ...]

    def resolve(self):
        if self.context.leaf_version != DEQUE_LEAF_VERSION:
            raise ScriptFailure("expected declared-bank RegScript leaf")
        annex = self.context.annex
        if len(self.witness) != 3 + int(annex is not None):
            raise ScriptFailure("invalid register witness framing")
        if annex is not None and self.witness[-1] != annex:
            raise ScriptFailure("register witness annex mismatch")
        _, item, control = self.witness[:3]
        size = witness_size(self.witness)
        program, leaf = resolve_leaf(item, control, self.context, size)
        return size, program, leaf


def verify_register_transaction(inputs, block_remaining_weight, *, plans=None, other_inputs=None):
    """Return remaining block weight and receipts in input order.

    First debit the block for everything except the RegScript inputs:
    header, counts, transaction overhead, outputs and all other inputs.
    Pass the physical witness size for each unrelated input to preserve
    indexing. It buys no ticks. Keep relay plans only on success.

    The host may supply other_inputs, a mapping from unrelated input
    indices to validated TxInput records. RegScript paths always come
    from the actual authenticated witness.
    """
    if type(block_remaining_weight) is not int or not 0 <= block_remaining_weight <= MAX_BLOCK_WEIGHT:
        raise ScriptFailure("invalid block weight balance")
    inputs = tuple(inputs)
    allowances = []
    tx_inputs = [None] * len(inputs)
    outputs = None
    sha_outputs = None
    for index, entry in enumerate(inputs):
        if not isinstance(entry, RegisterInput):
            if type(entry) is not int or not 0 <= entry <= MAX_BLOCK_WEIGHT:
                raise ScriptFailure("invalid physical witness size")
            if other_inputs is not None:
                tx_inputs[index] = other_inputs.get(index)
            continue
        if entry.context.input_index != index:
            raise ScriptFailure("RegScript context belongs to a different input index")
        # Authenticate before reading BUDGET. Resolve again on execution so
        # this pass never retains a transaction's worth of decoded programs.
        size, program, leaf = entry.resolve()
        tx_inputs[index] = TxInput.selected(entry.context, leaf, entry.witness[2])
        # The host authenticates the parsed outputs against this digest.
        # Check the fixed-size commitment before sharing the output table.
        if sha_outputs is None:
            sha_outputs = entry.context.sha_outputs
        elif sha_outputs != entry.context.sha_outputs:
            raise RuntimeError("host supplied conflicting transaction outputs")
        if outputs is None:
            outputs = entry.context.outputs
        amount = input_allowance(size, program)
        del program
        block_remaining_weight -= max(164 + size, amount)
        if block_remaining_weight < 0:
            raise ScriptFailure("block weight limit exceeded")
        allowances.append(TICKS_PER_CU * amount)

    fields = TxFields(tuple(tx_inputs), outputs)
    receipts = []
    for index, entry in enumerate(inputs):
        if isinstance(entry, RegisterInput):
            _, program, _ = entry.resolve()
            stream, item, control = entry.witness[:3]
            plan = PagePlan(len(program)) if plans is not None and len(program) > WHOLE_LIMIT else None
            receipt = execute_register(program, [stream], control, sighash_context=entry.context,
                                       annex=entry.context.annex, compute_ticks=allowances[len(receipts)],
                                       physical_program_bytes=len(item),
                                       schedule=execution_schedule(item, program), plan=plan,
                                       tx_inputs=fields)
            if plan is not None:
                plans[index] = plan
            receipts.append(receipt)
            del program
    return block_remaining_weight, receipts
