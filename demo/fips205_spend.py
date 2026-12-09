"""P2MR transaction and commitment fixture for the FIPS 205 Script spend."""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256

from inline_repeat import compact_size
from script_vm import SighashContext, tagged_hash, valid_control_size


LEAF_VERSION = 0xC2
SIBLING_HASH = sha256(b"FIPS 205 P2MR sibling leaf").digest()


@dataclass(frozen=True)
class P2mrTransaction:
    context: SighashContext
    control_block: bytes
    output_program: bytes
    serialized_output: bytes
    additional_outputs: tuple[bytes, ...] = ()

    def serialize(self, witness: bytes | None = None) -> bytes:
        """Serialize the same one-input transaction used to build the sighash."""
        ctx = self.context
        # The fixture supplies one native SegWit input with an empty scriptSig.
        assert ctx.input_outpoint is not None and ctx.input_sequence is not None
        vin = b"\x01" + ctx.input_outpoint + b"\x00" + ctx.input_sequence
        prefix = ctx.version.to_bytes(4, "little")
        if witness is not None:
            prefix += b"\x00\x01"
        vout = compact_size(1 + len(self.additional_outputs)) + self.serialized_output + b"".join(self.additional_outputs)
        return (prefix + vin + vout
                + (witness or b"") + ctx.lock_time.to_bytes(4, "little"))


def verify_p2mr_commitment(
    encoded_script: bytes, control_block: bytes, output_program: bytes,
    *, expected_leaf_version: int = LEAF_VERSION,
) -> bool:
    """Check the selected Script and its Merkle path against the output."""
    if (
        not valid_control_size(len(control_block), expected_leaf_version)
        or not control_block[0] & 1
        or len(output_program) != 32
    ):
        return False
    leaf_version = control_block[0] & 0xFE
    if leaf_version != expected_leaf_version:
        return False
    root = tagged_hash(
        b"TapLeaf",
        bytes([leaf_version]) + compact_size(len(encoded_script)) + encoded_script,
    )
    for offset in range(1, len(control_block), 32):
        sibling = control_block[offset:offset + 32]
        root = tagged_hash(b"TapBranch", b"".join(sorted((root, sibling))))
    return root == output_program


def make_p2mr_transaction(
    encoded_script: bytes, annex: bytes | None = None,
    *, leaf_version: int = LEAF_VERSION, sibling_hash: bytes | None = SIBLING_HASH,
    output_scriptpubkey: bytes | None = b"\x51",
) -> P2mrTransaction:
    """Build a one-input spend. A None sibling selects a single-leaf tree.

    A None destination pays back to the same P2MR output.
    """
    if sibling_hash is not None and len(sibling_hash) != 32:
        raise ValueError("P2MR sibling hash must be 32 bytes")
    control = bytes([leaf_version | 1]) + (sibling_hash or b"")
    if not valid_control_size(len(control), leaf_version):
        raise ValueError("this leaf version requires a Merkle sibling")
    blank = bytes(32)
    provisional = SighashContext(
        2, 0, blank, blank, blank, blank, blank, 0,
        leaf_version, annex,
    )
    leaf = provisional.tapleaf_hash(encoded_script)
    root = leaf
    if sibling_hash is not None:
        root = tagged_hash(b"TapBranch", b"".join(sorted((leaf, sibling_hash))))
    spent_spk = b"\x52\x20" + root
    prevout = bytes(range(32)) + (0).to_bytes(4, "little")
    amount = (100_000).to_bytes(8, "little")
    sequence = (0xFFFFFFFD).to_bytes(4, "little")
    output_spk = spent_spk if output_scriptpubkey is None else output_scriptpubkey
    output = (90_000).to_bytes(8, "little") + compact_size(len(output_spk)) + output_spk
    context = SighashContext(
        2, 0,
        sha256(prevout).digest(),
        sha256(amount).digest(),
        sha256(bytes([len(spent_spk)]) + spent_spk).digest(),
        sha256(sequence).digest(),
        sha256(output).digest(),
        0, leaf_version, annex,
        input_outpoint=prevout,
        input_amount=100_000,
        input_scriptpubkey=spent_spk,
        input_sequence=sequence,
        sha_single_output=sha256(output).digest(),
    )
    assert verify_p2mr_commitment(encoded_script, control, root, expected_leaf_version=leaf_version)
    return P2mrTransaction(context, control, root, output)
