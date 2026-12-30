"""RegScript transaction accounting for a host that has verified the spent outputs."""

from dataclasses import dataclass

from inline_repeat import MAX_BLOCK_WEIGHT
from page_schedule import PagePlan
from p2mr_transport import WHOLE_LIMIT, execution_schedule, resolve_program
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
        return size, resolve_program(item, control, self.context, size)


def verify_register_transaction(inputs, block_remaining_weight, *, plans=None, extensions=False):
    """Return remaining block weight and receipts in input order.

    First debit the block for everything except the RegScript inputs:
    header, counts, transaction overhead, outputs and all other inputs.
    Pass the physical witness size for each unrelated input to preserve
    indexing. It buys no ticks. Keep relay plans only on success.
    """
    if type(block_remaining_weight) is not int or not 0 <= block_remaining_weight <= MAX_BLOCK_WEIGHT:
        raise ScriptFailure("invalid block weight balance")
    inputs = tuple(inputs)
    allowances = []
    for index, entry in enumerate(inputs):
        if not isinstance(entry, RegisterInput):
            if type(entry) is not int or not 0 <= entry <= MAX_BLOCK_WEIGHT:
                raise ScriptFailure("invalid physical witness size")
            continue
        if entry.context.input_index != index:
            raise ScriptFailure("RegScript context belongs to a different input index")
        # Authenticate before reading BUDGET. Resolve again on execution so
        # this pass never retains a transaction's worth of decoded programs.
        size, program = entry.resolve()
        amount = input_allowance(size, program)
        del program
        block_remaining_weight -= max(164 + size, amount)
        if block_remaining_weight < 0:
            raise ScriptFailure("block weight limit exceeded")
        allowances.append(TICKS_PER_CU * amount)

    receipts = []
    for index, entry in enumerate(inputs):
        if isinstance(entry, RegisterInput):
            _, program = entry.resolve()
            stream, item, control = entry.witness[:3]
            plan = PagePlan(len(program)) if plans is not None and len(program) > WHOLE_LIMIT else None
            receipt = execute_register(program, [stream], control, sighash_context=entry.context,
                                       annex=entry.context.annex, compute_ticks=allowances[len(receipts)],
                                       physical_program_bytes=len(item),
                                       schedule=execution_schedule(item, program), plan=plan,
                                       extensions=extensions)
            if plan is not None:
                plans[index] = plan
            receipts.append(receipt)
            del program
    return block_remaining_weight, receipts
