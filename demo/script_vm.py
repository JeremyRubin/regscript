"""Executable model of candidate V_COMPRESSED Script opcodes.

The custom opcode bytes and tariffs below are DEMO ONLY. A compressed
spend with a transaction context authenticates the encoded leaf.
Signature checks require
caller-supplied verifiers; the reported SHA256 block count excludes work
inside those callbacks.
"""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import new as new_hash, sha1, sha256
from typing import Callable, Iterator, Sequence, TypeAlias

from indexed_hash import IndexedHashError, chain, chainset, merkle_path
from vector_hash import map_chains, map_hashes
from inline_repeat import MAX_BLOCK_WEIGHT, OP_SUCCESS, compact_size, expand
from witness_stream import WitnessStream, read_cost


Instruction: TypeAlias = str | bytes | int

# These OP_SUCCESSx bytes are private to this executable model. No BIP assigns
# them, and a real deployment must select and activate its own bytes.
DEMO_OPCODES = {
    "PUSHSIGHASH": 0xC3,
    "SHA256V": 0xC6,
    "UNPACK": 0xC7,
    "BITSLICE": 0xC8,
    "SHA256V_CHAINS": 0xC9,
    "SHA256V_PATH": 0xCA,
    "SHA256V_CHAIN": 0xCB,
}
ACTIVATED_SUCCESS = frozenset(DEMO_OPCODES.values())
# Private leaf versions isolate the experiment from ordinary compressed Script.
LOCALS_LEAF, STREAM_LEAF, LOCALS_STREAM_LEAF = 0xD6, 0xD8, 0xDA
SPLIT_STREAM_LEAF = 0xDC
LOCAL_GET, LOCAL_SET, WREAD = 0xCC, 0xCD, 0xCE
VECTOR_LEAF, VECTORIZE = 0xDE, 0xCF
VECTOR_KERNELS = (DEMO_OPCODES["SHA256V_CHAIN"], DEMO_OPCODES["SHA256V"])
PAGE_PRICED_STACK_LEAF = 0xE0


def _active_opcodes(version: int) -> frozenset[int]:
    active = ACTIVATED_SUCCESS
    if version == VECTOR_LEAF:
        return (active - {DEMO_OPCODES["SHA256V_CHAINS"]}) | {VECTORIZE}
    if version in (LOCALS_LEAF, LOCALS_STREAM_LEAF):
        active = active.union((LOCAL_GET, LOCAL_SET))
    if version in (STREAM_LEAF, LOCALS_STREAM_LEAF, SPLIT_STREAM_LEAF, PAGE_PRICED_STACK_LEAF):
        active = active.union((WREAD,))
    return active


VALID_HASH_TYPES = frozenset((0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83))
OPCODES = {
    "IF": 0x63,
    "NOTIF": 0x64,
    "ELSE": 0x67,
    "ENDIF": 0x68,
    "VERIFY": 0x69,
    "TOALTSTACK": 0x6B,
    "FROMALTSTACK": 0x6C,
    "2DROP": 0x6D,
    "2DUP": 0x6E,
    "2SWAP": 0x72,
    "DEPTH": 0x74,
    "DROP": 0x75,
    "DUP": 0x76,
    "OVER": 0x78,
    "PICK": 0x79,
    "ROLL": 0x7A,
    "ROT": 0x7B,
    "SWAP": 0x7C,
    "SIZE": 0x82,
    "EQUAL": 0x87,
    "EQUALVERIFY": 0x88,
    "ADD": 0x93,
    "SUB": 0x94,
    "NUMEQUAL": 0x9C,
    "NUMEQUALVERIFY": 0x9D,
    "LESSTHANOREQUAL": 0xA1,
    "RIPEMD160": 0xA6,
    "SHA1": 0xA7,
    "SHA256": 0xA8,
    "HASH160": 0xA9,
    "HASH256": 0xAA,
    "CODESEPARATOR": 0xAB,
    "CHECKSIG": 0xAC,
    **DEMO_OPCODES,
    "WREAD": WREAD,
}
OPCODE_NAMES = {byte: name for name, byte in OPCODES.items()}


class ScriptFailure(ValueError):
    """A Script or proposed resource rule failed in the model."""


def encode_script_num(value: int) -> bytes:
    if not isinstance(value, int):
        raise TypeError("Script number must be an integer")
    if value == 0:
        return b""
    magnitude = abs(value)
    output = bytearray()
    while magnitude:
        output.append(magnitude & 0xFF)
        magnitude >>= 8
    if output[-1] & 0x80:
        output.append(0x80 if value < 0 else 0)
    elif value < 0:
        output[-1] |= 0x80
    return bytes(output)


def decode_script_num(
    data: bytes, max_length: int = 4, *, require_minimal: bool = True
) -> int:
    if len(data) > max_length:
        raise ScriptFailure("Script number exceeds length limit")
    if require_minimal and data and (data[-1] & 0x7F) == 0 and (
        len(data) == 1 or not (data[-2] & 0x80)
    ):
        raise ScriptFailure("nonminimal Script number")
    if not data:
        return 0
    value = int.from_bytes(data, "little")
    if data[-1] & 0x80:
        return -(value & ~(0x80 << (8 * (len(data) - 1))))
    return value


def cast_to_bool(data: bytes) -> bool:
    return any(byte != 0 for byte in data[:-1]) or bool(
        data and data[-1] not in (0, 0x80)
    )


def serialize_witness(items: Sequence[bytes]) -> bytes:
    """Serialize one physical input witness, including its item count."""
    return compact_size(len(items)) + b"".join(
        compact_size(len(item)) + item for item in items
    )


def witness_size(items: Sequence[bytes]) -> int:
    return len(serialize_witness(items))


def _push_data(data: bytes) -> bytes:
    size = len(data)
    if size == 0:
        return b"\x00"
    if size <= 75:
        return bytes([size]) + data
    if size <= 0xFF:
        return b"\x4c" + bytes([size]) + data
    if size <= 0xFFFF:
        return b"\x4d" + size.to_bytes(2, "little") + data
    return b"\x4e" + size.to_bytes(4, "little") + data


def encode_script(instructions: Sequence[Instruction]) -> bytes:
    """Encode symbolic instructions to Script bytes with demo opcode bytes."""
    output = bytearray()
    for instruction in instructions:
        if isinstance(instruction, str):
            try:
                output.append(OPCODES[instruction.removeprefix("OP_")])
            except KeyError as exc:
                raise ValueError(f"unknown opcode {instruction}") from exc
        elif isinstance(instruction, bytes):
            output.extend(_push_data(instruction))
        elif isinstance(instruction, int):
            if instruction == -1:
                output.append(0x4F)
            elif instruction == 0:
                output.append(0)
            elif 1 <= instruction <= 16:
                output.append(0x50 + instruction)
            else:
                output.extend(_push_data(encode_script_num(instruction)))
        else:
            raise TypeError("instruction must be an opcode, bytes, or integer")
    return bytes(output)


def tagged_hash(tag: bytes, message: bytes) -> bytes:
    tag_hash = sha256(tag).digest()
    return sha256(tag_hash + tag_hash + message).digest()


def valid_control_size(size: int) -> bool:
    return 1 <= size <= 4097 and size % 32 == 1


_TAPBRANCH_PREFIX = sha256(b"TapBranch").digest() * 2


def _fold_control_path(leaf_hash: bytes, control: bytes, depth: int) -> bytes:
    root = leaf_hash
    for offset in range(1, 1 + 32 * depth, 32):
        sibling = control[offset:offset + 32]
        root = sha256(_TAPBRANCH_PREFIX + b"".join(sorted((root, sibling)))).digest()
    return root


def p2mr_root(leaf_hash: bytes, control: bytes) -> bytes:
    """Fold the sibling hashes of a well-formed control block."""
    return _fold_control_path(leaf_hash, control, len(control) // 32)


def _sha256_blocks(length: int) -> int:
    return (length + 9 + 63) // 64


@dataclass(frozen=True)
class CostSchedule:
    """Illustrative tariffs; none are proposed consensus values."""

    checksig: int = 50  # Existing BIP 342 cost for a nonempty signature.

    pushsighash: int = 25

    def sha256v(self, item_count: int, total_length: int) -> int:
        return _sha256_blocks(total_length) + (item_count + 7) // 8

    def unpack(self, bit_width: int, count: int) -> int:
        return count + (bit_width * count + 7) // 8


@dataclass(frozen=True)
class SighashContext:
    """BIP 341 transaction data needed for a BIP 342 extension.

    The five 32-byte hashes are the BIP 341 single-SHA256 transaction hashes
    of the fully serialized prevouts, amounts, spent scriptPubKeys, sequences,
    and outputs respectively. They must come from a fully specified
    transaction and its spent outputs; this class does not validate them.
    """

    version: int
    lock_time: int
    sha_prevouts: bytes
    sha_amounts: bytes
    sha_scriptpubkeys: bytes
    sha_sequences: bytes
    sha_outputs: bytes
    input_index: int
    leaf_version: int = 0xC2  # Demo V_COMPRESSED value; unassigned in BIP.
    annex: bytes | None = None
    input_outpoint: bytes | None = None
    input_amount: int | None = None
    input_scriptpubkey: bytes | None = None
    input_sequence: bytes | None = None
    sha_single_output: bytes | None = None

    def __post_init__(self) -> None:
        if not 0 <= self.version <= 0xFFFFFFFF:
            raise ValueError("transaction version out of range")
        if not 0 <= self.lock_time <= 0xFFFFFFFF:
            raise ValueError("transaction lock time out of range")
        if not 0 <= self.input_index <= 0xFFFFFFFF:
            raise ValueError("input index out of range")
        for name in (
            "sha_prevouts", "sha_amounts", "sha_scriptpubkeys",
            "sha_sequences", "sha_outputs",
        ):
            if len(getattr(self, name)) != 32:
                raise ValueError(f"{name} must be 32 bytes")
        if not 0 <= self.leaf_version <= 0xFE or self.leaf_version & 1:
            raise ValueError("leaf version must be an even byte")
        if self.annex is not None and not self.annex.startswith(b"\x50"):
            raise ValueError("annex must start with 0x50")
        for name, length in (("input_outpoint", 36), ("input_sequence", 4),
                             ("sha_single_output", 32)):
            value = getattr(self, name)
            if value is not None and len(value) != length:
                raise ValueError(f"{name} must be {length} bytes")
        if self.input_amount is not None and not 0 <= self.input_amount <= 0xFFFFFFFFFFFFFFFF:
            raise ValueError("input amount out of range")
        if self.input_scriptpubkey is not None and (
            len(self.input_scriptpubkey) != 34
            or self.input_scriptpubkey[:2] != b"\x52\x20"
        ):
            raise ValueError("input scriptPubKey must be a P2MR program")

    def tapleaf_hash(self, encoded_script: bytes) -> bytes:
        return tagged_hash(
            b"TapLeaf",
            bytes([self.leaf_version])
            + compact_size(len(encoded_script))
            + encoded_script,
        )

    def authenticate_leaf(self, program: bytes, control: bytes) -> bytes:
        """Authenticate the selected leaf against the spent P2MR output."""
        if not valid_control_size(len(control)):
            raise ScriptFailure("invalid P2MR control block")
        if control[0] != (self.leaf_version | 1):
            raise ScriptFailure("invalid P2MR leaf version")
        leaf_hash = self.tapleaf_hash(program)
        if self.input_scriptpubkey != b"\x52\x20" + p2mr_root(leaf_hash, control):
            raise ScriptFailure("P2MR leaf commitment mismatch")
        return leaf_hash

    def sigmsg(self, hash_type: int = 0, *, annex_digest: bytes | None = None) -> bytes:
        """BIP 341 SigMsg(hash_type, 1), including an optional annex."""
        if hash_type not in VALID_HASH_TYPES:
            raise ValueError("undefined BIP 341 hash type")
        anyonecanpay = bool(hash_type & 0x80)
        base_type = hash_type & 3
        message = (
            bytes([hash_type])
            + self.version.to_bytes(4, "little")
            + self.lock_time.to_bytes(4, "little")
        )
        if not anyonecanpay:
            message += (self.sha_prevouts + self.sha_amounts
                        + self.sha_scriptpubkeys + self.sha_sequences)
        if base_type not in (2, 3):
            message += self.sha_outputs
        message += bytes([2 + int(self.annex is not None)])
        if anyonecanpay:
            if (self.input_outpoint is None or self.input_amount is None
                    or self.input_scriptpubkey is None
                    or self.input_sequence is None):
                raise ValueError("ANYONECANPAY requires current input data")
            message += (
                self.input_outpoint
                + self.input_amount.to_bytes(8, "little")
                + compact_size(len(self.input_scriptpubkey))
                + self.input_scriptpubkey
                + self.input_sequence
            )
        else:
            message += self.input_index.to_bytes(4, "little")
        if self.annex is not None:
            message += (annex_digest if annex_digest is not None else
                        sha256(compact_size(len(self.annex)) + self.annex).digest())
        if base_type == 3:
            if self.sha_single_output is None:
                raise ValueError("SIGHASH_SINGLE has no corresponding output")
            message += self.sha_single_output
        return message

    def preimage(
        self, encoded_script: bytes, codesep_pos: int, hash_type: int = 0
    ) -> bytes:
        if not 0 <= codesep_pos <= 0xFFFFFFFF:
            raise ValueError("code-separator position out of range")
        return (
            b"\x00"  # BIP 341 epoch
            + self.sigmsg(hash_type)
            + self.tapleaf_hash(encoded_script)
            + b"\x00"  # BIP 342 key_version
            + codesep_pos.to_bytes(4, "little")
        )

    def digest(
        self, encoded_script: bytes, codesep_pos: int, hash_type: int = 0
    ) -> bytes:
        return tagged_hash(
            b"TapSighash", self.preimage(encoded_script, codesep_pos, hash_type)
        )

    def ancestor_digest(
        self, leaf_hash: bytes, control: bytes, depth: int, site: int, *,
        annex_digest: bytes | None = None,
    ) -> bytes:
        """Digest at the selected ancestor of the authenticated leaf and path."""
        if (len(leaf_hash) != 32 or not valid_control_size(len(control))
                or control[0] != (self.leaf_version | 1)
                or not 1 <= depth <= len(control) // 32):
            raise ScriptFailure("invalid signature ancestor depth or path")
        ancestor = _fold_control_path(leaf_hash, control, depth)
        extension = ancestor + b"\x00" + site.to_bytes(4, "little")
        return tagged_hash(b"RegScript/AncestorSighash",
                           b"\x00" + self.sigmsg(0, annex_digest=annex_digest) + extension)


def _sighash_setup_blocks(context: SighashContext, encoded_script: bytes) -> int:
    """Per-spend leaf and annex work, reused across all Script invocations."""
    leaf_message_length = 1 + len(compact_size(len(encoded_script))) + len(encoded_script)
    blocks = (
        _sha256_blocks(len(b"TapLeaf"))
        + _sha256_blocks(64 + leaf_message_length)
    )
    if context.annex is not None:
        blocks += _sha256_blocks(
            len(compact_size(len(context.annex))) + len(context.annex)
        )
    return blocks


def _sighash_call_blocks(preimage_length: int) -> int:
    return _sha256_blocks(len(b"TapSighash")) + _sha256_blocks(
        64 + preimage_length
    )


@dataclass(frozen=True)
class DecodedInstruction:
    opcode: int
    data: bytes | None
    position: int
    immediate: int | None = None


def _decode_script_iter(script: bytes, active_opcodes: frozenset[int]) -> Iterator[DecodedInstruction]:
    """Scan expanded Script without retaining one object per opcode."""
    offset = 0
    position = 0
    while offset < len(script):
        opcode = script[offset]
        offset += 1
        if opcode in OP_SUCCESS and opcode not in active_opcodes:
            yield DecodedInstruction(opcode, None, position)
            break
        if opcode in (LOCAL_GET, LOCAL_SET, VECTORIZE):
            if opcode == VECTORIZE:
                if offset == len(script) or script[offset] not in VECTOR_KERNELS:
                    raise ScriptFailure("missing or unsupported vector kernel")
            elif offset == len(script) or script[offset] >= 8:
                raise ScriptFailure("missing or invalid local slot")
            yield DecodedInstruction(opcode, None, position, immediate=script[offset])
            offset += 1
            position += 1
            continue
        if 1 <= opcode <= 75:
            length = opcode
        elif opcode in (0x4C, 0x4D, 0x4E):
            width = {0x4C: 1, 0x4D: 2, 0x4E: 4}[opcode]
            if offset + width > len(script):
                raise ScriptFailure("truncated push length")
            length = int.from_bytes(script[offset : offset + width], "little")
            offset += width
        else:
            yield DecodedInstruction(opcode, None, position)
            position += 1
            continue
        if offset + length > len(script):
            raise ScriptFailure("truncated pushed data")
        yield DecodedInstruction(opcode, script[offset : offset + length], position)
        position += 1
        offset += length


def decode_script(script: bytes, *, leaf_version: int = 0xC2) -> tuple[DecodedInstruction, ...]:
    """Parse a small Script for inspection; execution scans without a tuple."""
    return tuple(_decode_script_iter(script, _active_opcodes(leaf_version)))


@dataclass(frozen=True)
class ExecutionResult:
    stack: tuple[bytes, ...]
    altstack: tuple[bytes, ...]
    budget_remaining: int
    decoded_positions: int
    peak_stack_elements: int
    hash_calls: int
    hash_compression_blocks: int
    codesep_pos: int
    success_by_op_success: bool = False

    @property
    def budget_spent(self) -> int:
        return self.budget_initial - self.budget_remaining

    budget_initial: int = 0


CheckSig: TypeAlias = Callable[[bytes, bytes, bytes], bool]


def execute(
    script: bytes | Sequence[Instruction],
    initial_stack: Sequence[bytes],
    *,
    witness_items: Sequence[bytes],
    sighash_context: SighashContext | None = None,
    committed_script: bytes | None = None,
    require_cleanstack: bool = True,
    cost_schedule: CostSchedule = CostSchedule(),
    checksig: CheckSig | None = None,
    max_stack_element_size: int = 520,
) -> ExecutionResult:
    """Run expanded Script with a budget funded by the physical witness.

    ``committed_script`` is the encoded V_COMPRESSED item ``e``. The executed
    ``script`` is ``Expand(e)``; the caller must perform that expansion (or
    use ``execute_compressed``). A transaction context binds the encoded
    Script to its P2MR output before any opcode executes.
    The optional element limit tests a future leaf rule; consensus remains
    modeled with BIP 342's 520-byte default.
    """
    expanded = script if isinstance(script, bytes) else encode_script(script)
    w = witness_size(witness_items)
    encoded = committed_script if committed_script is not None else expanded
    version = sighash_context.leaf_version if sighash_context else 0xC2
    active_opcodes = _active_opcodes(version)
    cursor = None
    page_charge = 0
    leaf_hash = None
    if committed_script is not None:
        if w > MAX_BLOCK_WEIGHT:
            raise ScriptFailure("witness exceeds block weight")
        annex_present = bool(witness_items and witness_items[-1].startswith(b"\x50"))
        script_index = -3 if annex_present else -2
        if len(witness_items) < -script_index:
            raise ScriptFailure("missing encoded Script or control block")
        if witness_items[script_index] != committed_script:
            raise ScriptFailure("committed Script is not the witness Script item")
        if tuple(initial_stack) != tuple(witness_items[:script_index]):
            raise ScriptFailure("arguments differ from physical witness")
        if sighash_context is not None:
            leaf_hash = sighash_context.authenticate_leaf(encoded, witness_items[script_index + 1])
        if max(0, len(expanded) - len(encoded)) > w:
            raise ScriptFailure("witness-derived expansion budget exceeded")
    if version in (LOCALS_LEAF, STREAM_LEAF, LOCALS_STREAM_LEAF, SPLIT_STREAM_LEAF,
                   VECTOR_LEAF, PAGE_PRICED_STACK_LEAF):
        if committed_script is None:
            raise ScriptFailure("missing committed hybrid Script")
        if WREAD in active_opcodes:
            # The split trial prefixes the physical arguments with the
            # ordinary argument count. The remaining pages form the ROM.
            if version == SPLIT_STREAM_LEAF:
                if not initial_stack:
                    raise ScriptFailure("missing initial stack count")
                count = decode_script_num(initial_stack[0], 2)
                if not 0 <= count <= min(1000, len(initial_stack) - 1):
                    raise ScriptFailure("invalid initial stack count")
                cursor = WitnessStream.from_pages(initial_stack[count + 1:])
                initial_stack = initial_stack[1:count + 1]
            else:
                cursor = WitnessStream.from_pages(initial_stack)
                if version == PAGE_PRICED_STACK_LEAF:
                    page_charge = len(initial_stack)
                initial_stack = ()
    decoded_positions = 0
    success_by_op_success = False
    for instruction in _decode_script_iter(expanded, active_opcodes):
        decoded_positions += 1
        if instruction.opcode in OP_SUCCESS and instruction.opcode not in active_opcodes:
            success_by_op_success = True
            break
    if committed_script is not None and decoded_positions > w:
        raise ScriptFailure("witness-derived opcode-position budget exceeded")
    if sighash_context is not None:
        physical_annex = (
            witness_items[-1]
            if witness_items and witness_items[-1].startswith(b"\x50")
            else None
        )
        if physical_annex != sighash_context.annex:
            raise ScriptFailure("sighash annex differs from physical witness")
    budget = 50 + w
    if success_by_op_success:
        return ExecutionResult(
            stack=(), altstack=(), budget_remaining=budget,
            decoded_positions=decoded_positions, peak_stack_elements=0,
            hash_calls=0, hash_compression_blocks=0,
            codesep_pos=0xFFFFFFFF, success_by_op_success=True,
            budget_initial=budget,
        )
    stack = list(initial_stack)
    slots: dict[int, bytes] = {}
    if any(len(value) > max_stack_element_size for value in stack):
        raise ScriptFailure(
            f"initial stack element exceeds {max_stack_element_size} bytes"
        )
    if len(stack) > 1000:
        raise ScriptFailure("initial stack exceeds 1000 elements")
    altstack: list[bytes] = []
    branches: list[bool] = []
    inactive_branches = 0
    peak = len(stack)
    hash_calls = 0
    hash_compression_blocks = 0
    codesep_pos = 0xFFFFFFFF
    # P2MR must authenticate this TapLeaf before Script execution. Retain its
    # hash and the possibly large annex hash once per spend.
    if sighash_context is not None:
        if leaf_hash is None:
            leaf_hash = sighash_context.tapleaf_hash(encoded)
        annex_digest = (
            sha256(compact_size(len(sighash_context.annex))
                   + sighash_context.annex).digest()
            if sighash_context.annex is not None else None
        )
        hash_calls += 2 + int(sighash_context.annex is not None)
        hash_compression_blocks += _sighash_setup_blocks(sighash_context, encoded)
    else:
        leaf_hash = None
        annex_digest = None

    def require(count: int) -> None:
        if len(stack) < count:
            raise ScriptFailure("stack underflow")

    def debit(cost: int) -> None:
        nonlocal budget
        budget -= cost
        if budget < 0:
            raise ScriptFailure("validation budget exhausted")

    debit(page_charge)

    def push(value: bytes) -> None:
        nonlocal peak
        if len(value) > max_stack_element_size:
            raise ScriptFailure(
                f"stack element exceeds {max_stack_element_size} bytes"
            )
        stack.append(value)
        live = len(stack) + len(altstack) + len(slots)
        if live > 1000:
            raise ScriptFailure("stack exceeds 1000 elements")
        peak = max(peak, live)

    def digest_at(position: int, hash_type: int) -> bytes:
        nonlocal hash_calls, hash_compression_blocks
        if sighash_context is None or leaf_hash is None:
            raise ScriptFailure("transaction signature hash context is missing")
        if hash_type & 0x80 and (
            sighash_context.input_outpoint is None
            or sighash_context.input_amount is None
            or sighash_context.input_scriptpubkey is None
            or sighash_context.input_sequence is None
        ):
            raise ScriptFailure("ANYONECANPAY requires current input data")
        if hash_type & 3 == 3 and sighash_context.sha_single_output is None:
            raise ScriptFailure("SIGHASH_SINGLE has no corresponding output")
        sigmsg = sighash_context.sigmsg(hash_type, annex_digest=annex_digest)
        preimage = (
            b"\x00" + sigmsg + leaf_hash + b"\x00"
            + position.to_bytes(4, "little")
        )
        hash_calls += 2
        hash_compression_blocks += _sighash_call_blocks(len(preimage))
        return tagged_hash(b"TapSighash", preimage)

    for instruction in _decode_script_iter(expanded, active_opcodes):
        opcode = instruction.opcode
        active = inactive_branches == 0
        if opcode in (0x63, 0x64):  # IF / NOTIF
            if active:
                require(1)
                condition = stack.pop()
                if condition not in (b"", b"\x01"):
                    raise ScriptFailure("nonminimal IF argument")
                truth = bool(condition)
                execute_branch = truth if opcode == 0x63 else not truth
            else:
                execute_branch = False
            branches.append(execute_branch)
            inactive_branches += int(not execute_branch)
            continue
        if opcode == 0x67:  # ELSE
            if not branches:
                raise ScriptFailure("ELSE without IF")
            inactive_branches += 1 if branches[-1] else -1
            branches[-1] = not branches[-1]
            continue
        if opcode == 0x68:  # ENDIF
            if not branches:
                raise ScriptFailure("ENDIF without IF")
            inactive_branches -= int(not branches.pop())
            continue
        if not active:
            continue
        if opcode in (LOCAL_GET, LOCAL_SET):
            debit(1)
            if opcode == LOCAL_GET:
                if instruction.immediate not in slots:
                    raise ScriptFailure("read from unset local")
                push(slots[instruction.immediate])
            else:
                require(1)
                slots[instruction.immediate] = stack.pop()
        elif opcode == WREAD:
            require(1)
            size = decode_script_num(stack.pop())
            if version != PAGE_PRICED_STACK_LEAF:
                debit(read_cost(size))
            push(cursor.read(size))
        elif instruction.data is not None:
            push(instruction.data)
        elif opcode == 0:
            push(b"")
        elif opcode == 0x4F:
            push(b"\x81")
        elif 0x51 <= opcode <= 0x60:
            push(encode_script_num(opcode - 0x50))
        elif opcode == 0x69:  # VERIFY
            require(1)
            if not cast_to_bool(stack.pop()):
                raise ScriptFailure("VERIFY failed")
        elif opcode == 0x6B:  # TOALTSTACK
            require(1)
            altstack.append(stack.pop())
        elif opcode == 0x6C:  # FROMALTSTACK
            if not altstack:
                raise ScriptFailure("altstack underflow")
            push(altstack.pop())
        elif opcode == 0x6D:  # 2DROP
            require(2)
            del stack[-2:]
        elif opcode == 0x6E:  # 2DUP
            require(2)
            push(stack[-2])
            push(stack[-2])
        elif opcode == 0x72:  # 2SWAP
            require(4)
            stack[-4:] = stack[-2:] + stack[-4:-2]
        elif opcode == 0x74:  # DEPTH
            push(encode_script_num(len(stack)))
        elif opcode == 0x75:  # DROP
            require(1)
            stack.pop()
        elif opcode == 0x76:  # DUP
            require(1)
            push(stack[-1])
        elif opcode == 0x78:  # OVER
            require(2)
            push(stack[-2])
        elif opcode == 0x79:  # PICK
            require(1)
            depth = decode_script_num(stack.pop(), require_minimal=False)
            if depth < 0 or depth >= len(stack):
                raise ScriptFailure("PICK depth out of range")
            push(stack[-1 - depth])
        elif opcode == 0x7A:  # ROLL
            require(1)
            depth = decode_script_num(stack.pop(), require_minimal=False)
            if depth < 0 or depth >= len(stack):
                raise ScriptFailure("ROLL depth out of range")
            push(stack.pop(-1 - depth))
        elif opcode == 0x7B:  # ROT
            require(3)
            stack.append(stack.pop(-3))
        elif opcode == 0x7C:  # SWAP
            require(2)
            stack[-2:] = stack[-2:][::-1]
        elif opcode == 0x82:  # SIZE
            require(1)
            push(encode_script_num(len(stack[-1])))
        elif opcode in (0x87, 0x88):  # EQUAL / EQUALVERIFY
            require(2)
            equal = stack.pop() == stack.pop()
            if opcode == 0x88:
                if not equal:
                    raise ScriptFailure("EQUALVERIFY failed")
            else:
                push(b"\x01" if equal else b"")
        elif opcode in (0x93, 0x94):  # ADD / SUB
            require(2)
            right = decode_script_num(stack.pop(), require_minimal=False)
            left = decode_script_num(stack.pop(), require_minimal=False)
            push(encode_script_num(left + right if opcode == 0x93 else left - right))
        elif opcode in (0x9C, 0x9D):  # NUMEQUAL / NUMEQUALVERIFY
            require(2)
            right = decode_script_num(stack.pop(), require_minimal=False)
            left = decode_script_num(stack.pop(), require_minimal=False)
            equal = left == right
            if opcode == 0x9D:
                if not equal:
                    raise ScriptFailure("NUMEQUALVERIFY failed")
            else:
                push(b"\x01" if equal else b"")
        elif opcode == 0xA1:  # LESSTHANOREQUAL
            require(2)
            right = decode_script_num(stack.pop(), require_minimal=False)
            left = decode_script_num(stack.pop(), require_minimal=False)
            push(b"\x01" if left <= right else b"")
        elif opcode in (0xA6, 0xA7, 0xA8, 0xA9, 0xAA):
            require(1)
            value = stack[-1]
            blocks = _sha256_blocks(len(value))
            if opcode in (0xA9, 0xAA):
                blocks += _sha256_blocks(32)
            debit(blocks)
            stack.pop()
            if opcode == 0xA6:
                digest = new_hash("ripemd160", value).digest()
            elif opcode == 0xA7:
                digest = sha1(value).digest()
            elif opcode == 0xA8:
                digest = sha256(value).digest()
            elif opcode == 0xA9:
                digest = new_hash("ripemd160", sha256(value).digest()).digest()
            else:
                digest = sha256(sha256(value).digest()).digest()
            push(digest)
            hash_calls += 1 if opcode in (0xA6, 0xA7, 0xA8) else 2
            hash_compression_blocks += blocks
        elif opcode == 0xAB:  # CODESEPARATOR
            codesep_pos = instruction.position
        elif opcode == DEMO_OPCODES["PUSHSIGHASH"]:
            require(1)
            hash_type = decode_script_num(stack[-1], 2)
            if hash_type not in VALID_HASH_TYPES:
                raise ScriptFailure("undefined BIP 341 hash type")
            if sighash_context is None:
                raise ScriptFailure("sighash push needs transaction context")
            debit(cost_schedule.pushsighash)
            stack.pop()
            push(digest_at(codesep_pos, hash_type))
        elif opcode == DEMO_OPCODES["SHA256V"]:
            require(2)
            item_count = decode_script_num(stack[-2], 1)
            result_length = decode_script_num(stack[-1], 1)
            if not 1 <= item_count <= 64 or not 1 <= result_length <= 32:
                raise ScriptFailure("SHA256V item count or result length out of range")
            require(item_count + 2)
            parts = stack[-item_count - 2:-2]
            if any(len(part) > 520 for part in parts):
                raise ScriptFailure("SHA256V segment exceeds 520 bytes")
            total_length = sum(map(len, parts))
            if total_length > 1024:
                raise ScriptFailure("SHA256V total input exceeds 1024 bytes")
            debit(cost_schedule.sha256v(item_count, total_length))
            hasher = sha256()
            for part in parts:
                hasher.update(part)
            del stack[-item_count - 2:]
            push(hasher.digest()[:result_length])
            hash_calls += 1
            hash_compression_blocks += _sha256_blocks(total_length)
        elif opcode == DEMO_OPCODES["BITSLICE"]:
            require(4)
            data, *fields = stack[-4:]
            offset, width, size = (decode_script_num(item) for item in fields)
            if not 1 <= size <= 520 or not 0 <= width <= 8 * size:
                raise ScriptFailure("BITSLICE output width out of range")
            if len(data) > 520 or offset < 0 or offset + width > 8 * len(data):
                raise ScriptFailure("BITSLICE input range invalid")
            # Read only the bytes intersecting the requested bit range.
            end = (offset + width + 7) // 8
            debit(1 + size)
            window = int.from_bytes(data[offset // 8:end], "big")
            value = (window >> (8 * end - offset - width)) & ((1 << width) - 1)
            del stack[-4:]
            push(value.to_bytes(size, "big"))
        elif opcode == DEMO_OPCODES["SHA256V_CHAIN"]:
            # Stack: state start prefix... end width size k
            require(4)
            end, width, size, k = (decode_script_num(x) for x in stack[-4:])
            if not 0 <= k <= 62:
                raise ScriptFailure("scalar chain prefix count out of range")
            require(k + 6)
            start = decode_script_num(stack[-k - 5])
            try:
                result = chain(stack[-k - 4:-4], stack[-k - 6], start, end,
                               width, size, debit=debit)
            except IndexedHashError as error:
                raise ScriptFailure(str(error)) from error
            del stack[-k - 6:]
            push(result.values[0])
            hash_calls += result.calls
            hash_compression_blocks += result.blocks
        elif opcode == VECTORIZE and instruction.immediate == DEMO_OPCODES["SHA256V"]:
            # Stack: items... prefix... lanes width size k
            require(4)
            lanes, width, size, k = (decode_script_num(x) for x in stack[-4:])
            if not 1 <= lanes <= 64 or not 0 <= k <= 62:
                raise ScriptFailure("invalid hash map dimensions")
            consumed = lanes + k + 4
            require(consumed)
            data = stack[-consumed:-4 - k]
            try:
                result = map_hashes(stack[-4 - k:-4], data, width, size, debit=debit)
            except IndexedHashError as error:
                raise ScriptFailure(str(error)) from error
            del stack[-consumed:]
            for value in result.values:
                push(value)
            hash_calls += result.calls
            hash_compression_blocks += result.blocks
        elif opcode in (DEMO_OPCODES["SHA256V_CHAINS"], DEMO_OPCODES["SHA256V_PATH"], VECTORIZE):
            chains = opcode != DEMO_OPCODES["SHA256V_PATH"]
            nparams = 5 if chains else 6
            require(nparams)
            params = [decode_script_num(x) for x in stack[-nparams:]]
            k = params[-1]
            if not 0 <= k <= 64:
                raise ScriptFailure("indexed hash prefix count out of range")
            if chains:
                lanes, end, width, size, _ = params
                if not 1 <= lanes <= 64:
                    raise ScriptFailure("indexed hash lane count out of range")
                consumed = 2 * lanes + k + nparams
                require(consumed)
                first = len(stack) - consumed
                states = stack[first:first + lanes]
                starts = [decode_script_num(x) for x in stack[first + lanes:first + 2 * lanes]]
            else:
                index, depth, width, size, hash_leaf, _ = params
                if not 0 <= depth <= 128 or hash_leaf not in (0, 1):
                    raise ScriptFailure("indexed hash path depth or mode out of range")
                consumed = depth + 1 + k + nparams
                require(consumed)
                first = len(stack) - consumed
                node = stack[first + depth]
                siblings = stack[first:first + depth][::-1]
            prefix = stack[len(stack) - nparams - k:-nparams]
            try:
                if chains:
                    kernel = map_chains if opcode == VECTORIZE else chainset
                    result = kernel(prefix, starts, states, end, width, size, debit=debit)
                else:
                    result = merkle_path(prefix, index, node, siblings, width, size,
                                         hash_leaf=bool(hash_leaf), debit=debit)
            except IndexedHashError as error:
                raise ScriptFailure(str(error)) from error
            del stack[-consumed:]
            for value in result.values:
                push(value)
            hash_calls += result.calls
            hash_compression_blocks += result.blocks
        elif opcode == DEMO_OPCODES["UNPACK"]:
            require(5)
            data = stack[-5]
            bit_offset = decode_script_num(stack[-4], 2)
            bit_width = decode_script_num(stack[-3], 1)
            count = decode_script_num(stack[-2], 2)
            bit_order = decode_script_num(stack[-1], 1)
            if not 1 <= bit_width <= 16 or not 1 <= count <= 256:
                raise ScriptFailure("UNPACK bit width or count out of range")
            if bit_order not in (0, 1):
                raise ScriptFailure("UNPACK bit order out of range")
            if len(data) > 520 or not 0 <= bit_offset <= 8 * len(data):
                raise ScriptFailure("UNPACK data length or offset out of range")
            if bit_offset + bit_width * count > 8 * len(data):
                raise ScriptFailure("UNPACK bit range exceeds data")
            if len(stack) + len(altstack) + len(slots) - 5 + count > 1000:
                raise ScriptFailure("stack exceeds 1000 elements")
            debit(cost_schedule.unpack(bit_width, count))
            del stack[-5:]
            for symbol in range(count):
                value = 0
                for bit_index in range(bit_width):
                    position = bit_offset + symbol * bit_width + bit_index
                    byte = data[position // 8]
                    if bit_order == 0:
                        bit = (byte >> (7 - position % 8)) & 1
                        value = (value << 1) | bit
                    else:
                        bit = (byte >> (position % 8)) & 1
                        value |= bit << bit_index
                push(encode_script_num(value))
        elif opcode == 0xAC:  # CHECKSIG: never mock a successful signature.
            require(2)
            pubkey = stack.pop()
            signature = stack.pop()
            if signature:
                debit(cost_schedule.checksig)
                if len(signature) != 64 or checksig is None or sighash_context is None:
                    raise ScriptFailure("CHECKSIG needs a 64-byte signature and verifier")
                digest = digest_at(codesep_pos, 0)
                verified = checksig(signature, pubkey, digest)
            else:
                verified = False
            push(b"\x01" if verified else b"")
        else:
            raise ScriptFailure(f"unsupported opcode 0x{opcode:02x}")
    if branches:
        raise ScriptFailure("unbalanced IF/ENDIF")
    if cursor is not None:
        cursor.finish()
    if require_cleanstack and (len(stack) != 1 or not cast_to_bool(stack[0])):
        raise ScriptFailure("Script did not finish with one true stack item")
    return ExecutionResult(
        stack=tuple(stack), altstack=tuple(altstack),
        budget_remaining=budget, decoded_positions=decoded_positions,
        peak_stack_elements=peak, hash_calls=hash_calls,
        hash_compression_blocks=hash_compression_blocks,
        codesep_pos=codesep_pos, budget_initial=50 + w,
    )


def execute_compressed(
    encoded_script: bytes,
    initial_stack: Sequence[bytes],
    control_block: bytes,
    *,
    annex: bytes | None = None,
    sighash_context: SighashContext | None = None,
    require_cleanstack: bool = True,
    cost_schedule: CostSchedule = CostSchedule(),
    checksig: CheckSig | None = None,
    max_stack_element_size: int = 520,
) -> ExecutionResult:
    """Expand and execute the encoded Script under the supplied transaction context."""
    witness_items = [*initial_stack, encoded_script, control_block]
    if annex is not None:
        witness_items.append(annex)
    w = witness_size(witness_items)
    expanded = expand(encoded_script, w)
    return execute(
        expanded, initial_stack, witness_items=witness_items,
        sighash_context=sighash_context, committed_script=encoded_script,
        require_cleanstack=require_cleanstack, cost_schedule=cost_schedule,
        checksig=checksig,
        max_stack_element_size=max_stack_element_size,
    )
