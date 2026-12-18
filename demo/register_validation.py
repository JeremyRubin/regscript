"""RegScript transaction accounting for a host that has verified the spent outputs."""

from dataclasses import dataclass

from page_schedule import PagePlan
from p2mr_transport import WHOLE_LIMIT, execution_schedule, resolve_program
from register_vm import DEQUE_LEAF_VERSION, execute_register, reserve_transaction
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


def verify_register_transaction(inputs, block_remaining_cu, *, plans=None):
    """Check the participating leaves and return (remaining block CU, receipts).

    The host supplies all inputs of one transaction in order. An integer
    instead of RegisterInput is the physical witness size of an input checked
    under other consensus rules. An empty sibling witness in a SegWit
    transaction occupies one byte. Use zero for an absent witness field.
    The host checks block weight and other input types independently.
    For relay, pass an empty dictionary and use its page plans only after
    the transaction succeeds. Keys are transaction input indices.
    """
    inputs = tuple(inputs)
    if any(isinstance(entry, RegisterInput) and entry.context.input_index != index
           for index, entry in enumerate(inputs)):
        raise ScriptFailure("RegScript context belongs to a different input index")

    # Resolve authenticated contributions before executing any script. Decode
    # again on execution to avoid retaining all decoded programs in a transaction.
    contributions = (entry.resolve() if isinstance(entry, RegisterInput) else (entry, None)
                     for entry in inputs)
    block_after, ticks = reserve_transaction(contributions, block_remaining_cu)
    receipts = []
    for index, entry in enumerate(inputs):
        if isinstance(entry, RegisterInput):
            _, program = entry.resolve()
            stream, item, control = entry.witness[:3]
            plan = PagePlan(len(program)) if plans is not None and len(program) > WHOLE_LIMIT else None
            receipt = execute_register(program, [stream], control, sighash_context=entry.context,
                                       annex=entry.context.annex, compute_ticks=ticks,
                                       physical_program_bytes=len(item),
                                       schedule=execution_schedule(item, program), plan=plan)
            if plan is not None:
                plans[index] = plan
            ticks = receipt.budget_remaining
            receipts.append(receipt)
            del program
    return block_after, receipts
