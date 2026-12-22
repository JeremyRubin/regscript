"""Expose the exports and target of each raw P2MR proof for the delegation scan.

The caller validates each input's ordinary spending conditions at every depth.
"""

from collections.abc import Sequence
from dataclasses import dataclass

from inline_repeat import compact_size
from script_vm import ScriptFailure, tagged_hash


@dataclass(frozen=True)
class Authorization:
    exports: tuple[bytes, ...]
    target: bytes | None


def input_authorization(spent_scriptpubkey: bytes, witness: Sequence[bytes],
                        delegation_version: int) -> Authorization:
    """Authenticate the path and apply the selector/witness rules for this input."""
    if len(spent_scriptpubkey) != 34 or spent_scriptpubkey[:2] != b"\x52\x20":
        return Authorization((), None)
    if len(witness) < 2:
        raise ScriptFailure("missing P2MR witness")
    has_annex = witness[-1].startswith(b"\x50")
    if has_annex and len(witness) < 3:
        raise ScriptFailure("P2MR annex without a control block")
    end = len(witness) - int(has_annex)
    payload, control = witness[end - 2], witness[end - 1]
    if not 1 <= len(control) <= 4097 or len(control) % 32 != 1 or not control[0] & 1:
        raise ScriptFailure("invalid P2MR control block")

    version = control[0] & 0xfe
    path = [tagged_hash(b"TapLeaf", bytes([version]) + compact_size(len(payload)) + payload)]
    for offset in range(1, len(control), 32):
        sibling = control[offset:offset + 32]
        path.append(tagged_hash(b"TapBranch", b"".join(sorted((path[-1], sibling)))))
    if path[-1] != spent_scriptpubkey[2:]:
        raise ScriptFailure("P2MR root mismatch")

    selector = payload[0] if payload else 0x00
    if version != delegation_version or 0x81 <= selector <= 0xfe:
        return Authorization(tuple(path), None)
    if has_annex or len(witness) != 2:
        raise ScriptFailure("active delegation requires only the leaf and control block")

    depth = len(path) - 1
    if selector == 0x00:
        if depth == 0:
            raise ScriptFailure("sibling request requires positive depth")
        return Authorization(tuple(path[1:]), control[1:33])

    first_export_index = depth if selector == 0xff else selector
    if first_export_index > depth:
        raise ScriptFailure("delegation selector exceeds path depth")
    return Authorization(tuple(path[first_export_index:]), path[first_export_index])


def check_delegations(inputs: Sequence[Authorization]) -> None:
    """Resolve earlier sources. Ordinary source validation remains the caller's job."""
    unsatisfied_targets = set()
    for entry in reversed(inputs):
        unsatisfied_targets.difference_update(entry.exports)
        if entry.target is not None:
            unsatisfied_targets.add(entry.target)
    if unsatisfied_targets:
        raise ScriptFailure("delegation has no earlier source")
