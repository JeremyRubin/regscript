"""Transaction digest caching and timelock checks for an authenticated register leaf."""

from dataclasses import dataclass
from functools import cached_property

from register_encoding import TxField
from register_policy import TimelockMode
from script_vm import ScriptFailure, SighashContext, tagged_hash


LOCKTIME_THRESHOLD = 500_000_000
SEQUENCE_FINAL = 0xFFFFFFFF
SEQUENCE_DISABLE = 1 << 31
SEQUENCE_TYPE = 1 << 22
SEQUENCE_MASK = 0xFFFF


@dataclass(frozen=True)
class TxInput:
    """Host-validated spent output and input data, indexed by transaction position.

    A script-path host supplies the authenticated leaf and sibling bytes
    after removing the control byte and any Taproot internal key. Key-path
    spends and other ineligible inputs have no leaf.
    """

    prevout: bytes | None
    sequence: bytes | None
    amount: int | None
    script: bytes | None
    leaf_hash: bytes | None = None
    siblings: bytes | memoryview = b""

    def __post_init__(self):
        if self.prevout is not None and len(self.prevout) != 36:
            raise ValueError("expected a 36-byte outpoint")
        if self.sequence is not None and len(self.sequence) != 4:
            raise ValueError("expected a four-byte sequence")
        if self.leaf_hash is None:
            if self.siblings:
                raise ValueError("missing path leaf hash")
        elif len(self.leaf_hash) != 32 or len(self.siblings) > 4096 or len(self.siblings) % 32:
            raise ValueError("invalid authenticated path")

    @classmethod
    def selected(cls, context, leaf_hash, control):
        return cls(context.input_outpoint, context.input_sequence, context.input_amount,
                   context.input_scriptpubkey, leaf_hash, memoryview(control)[1:])


def _sum_amounts(amounts):
    total = 0
    for amount in amounts:
        if amount is None:
            raise RuntimeError("host omitted transaction amount")
        if amount < 0 or total + amount >= 1 << 64:
            raise RuntimeError("host transaction amount out of range")
        total += amount
    return total


@dataclass(frozen=True)
class TxFields:
    """One host view shared by every input in a transaction.

    Partial test fixtures need only provide the data their scripts read.
    Compute each aggregate at most once, even across repeated TXGETs.
    """

    inputs: tuple[TxInput | None, ...]
    outputs: tuple[tuple[int, bytes], ...] | None

    @cached_property
    def spending_total(self):
        if not self.inputs:
            raise RuntimeError("host omitted transaction inputs")
        return _sum_amounts(entry.amount if entry is not None else None for entry in self.inputs)

    @cached_property
    def fee(self):
        if self.outputs is None:
            raise RuntimeError("host omitted transaction outputs")
        paid = _sum_amounts(amount for amount, _ in self.outputs)
        if paid > self.spending_total:
            raise RuntimeError("host reported outputs exceeding spent inputs")
        return self.spending_total - paid

    @classmethod
    def for_inputs(cls, context, inputs):
        return inputs if isinstance(inputs, cls) else cls(tuple(inputs), context.outputs)

    @classmethod
    def authenticated(cls, context, leaf, control, inputs):
        current = TxInput.selected(context, leaf, control)
        view = cls.for_inputs(context, (current,) if inputs is None else inputs)
        index = context.input_index
        if index >= len(view.inputs) or view.inputs[index] != current:
            raise RuntimeError("host input data disagrees with authenticated spend")
        return view


def _input(inputs, index):
    if index >= len(inputs):
        raise ScriptFailure("transaction input index out of range")
    if inputs[index] is None:
        raise RuntimeError("host omitted transaction input data")
    return inputs[index]


def selected_path(inputs, index):
    entry = _input(inputs, index)
    if entry.leaf_hash is None:
        raise ScriptFailure("input has no authenticated script path")
    return entry


def tx_field(context, view, field, index):
    """Distinguish an absent field in the transaction from missing host data."""
    inputs = view.inputs
    if field == TxField.VERSION:
        return context.version.to_bytes(4, "little")
    if field == TxField.LOCKTIME:
        return context.lock_time.to_bytes(4, "little")
    if field == TxField.INPUT_COUNT:
        return len(inputs).to_bytes(4, "little")
    if field == TxField.INPUT_INDEX:
        return context.input_index.to_bytes(4, "little")
    if field == TxField.HAS_ANNEX:
        return bytes([context.annex is not None])
    if field == TxField.SPENDING_TOTAL:
        return view.spending_total.to_bytes(8, "little")
    if field == TxField.TX_FEE:
        return view.fee.to_bytes(8, "little")
    if field == TxField.INPUT_LEAFHASH:
        return selected_path(inputs, index).leaf_hash
    if field in (TxField.OUTPUT_COUNT, TxField.OUTPUT_AMOUNT, TxField.OUTPUT_SCRIPT):
        outputs = view.outputs
        if outputs is None:
            raise RuntimeError("host omitted transaction outputs")
        if field == TxField.OUTPUT_COUNT:
            return len(outputs).to_bytes(4, "little")
        if index >= len(outputs):
            raise ScriptFailure("transaction output index out of range")
        amount, script = outputs[index]
        return amount.to_bytes(8, "little") if field == TxField.OUTPUT_AMOUNT else script

    entry = _input(inputs, index)
    if field == TxField.INPUT_PREVOUT:
        value = entry.prevout
    elif field == TxField.INPUT_SEQUENCE:
        value = entry.sequence
    elif field == TxField.INPUT_AMOUNT:
        value = entry.amount
    else:
        value = entry.script
    if value is None:
        raise RuntimeError("host omitted " + field.name)
    return value.to_bytes(8, "little") if field == TxField.INPUT_AMOUNT else value


class RegisterAuth:
    def __init__(
        self, context: SighashContext, leaf_hash: bytes,
        annex_hash: bytes | None,
    ):
        self.context = context
        self.leaf_hash = leaf_hash
        self.annex_hash = annex_hash
        self._cached_position = None
        self._digests: dict[int, bytes] = {}

    def digest(self, hash_type: int, position: int = 0xFFFFFFFF) -> bytes:
        if position != self._cached_position:
            self._cached_position = position
            self._digests.clear()
        if hash_type not in self._digests:
            try:
                message = self.context.sigmsg(hash_type, annex_digest=self.annex_hash)
            except ValueError as error:
                raise ScriptFailure(str(error)) from error
            extension = self.leaf_hash + b"\x00" + position.to_bytes(4, "little")
            self._digests[hash_type] = tagged_hash(b"TapSighash", b"\x00" + message + extension)
        return self._digests[hash_type]

    def check_timelock(self, mode: TimelockMode, amount: int) -> bool:
        if self.context.input_sequence is None:
            return False
        sequence = int.from_bytes(self.context.input_sequence, "little")
        lock_time = self.context.lock_time
        if mode == TimelockMode.ABS_HEIGHT:
            return sequence != SEQUENCE_FINAL and 0 <= amount <= lock_time < LOCKTIME_THRESHOLD
        if mode == TimelockMode.ABS_TIME:
            return sequence != SEQUENCE_FINAL and LOCKTIME_THRESHOLD <= amount <= lock_time
        if mode not in (TimelockMode.REL_BLOCKS, TimelockMode.REL_TIME512):
            return False
        return (
            self.context.version >= 2 and not (sequence & SEQUENCE_DISABLE)
            and bool(sequence & SEQUENCE_TYPE) == (mode == TimelockMode.REL_TIME512)
            and 0 <= amount <= (sequence & SEQUENCE_MASK)
        )
