"""P2MR path authentication and the proposed transaction-local delegation scan.

The caller still validates each input's ordinary spending conditions. Depth-zero
paths follow the spending rule assumed by the draft (bitcoin/bips#2388).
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

    if version != delegation_version or (payload and payload[0] > 128):
        return Authorization(tuple(path), None)
    if has_annex or len(witness) != 2:
        raise ScriptFailure("active delegation requires only the leaf and control block")
    if not payload:
        return Authorization((path[-1],), path[-1])
    selector = payload[0]
    scope = max(1, selector)
    if scope >= len(path):
        raise ScriptFailure("delegation selector exceeds path depth")
    target = path[selector] if selector else control[1:33]
    return Authorization(tuple(path[scope:]), target)


def check_delegations(inputs: Sequence[Authorization]) -> None:
    """Resolve earlier sources. Ordinary source validation remains the caller's job."""
    pending = set()
    for entry in reversed(inputs):
        pending.difference_update(entry.exports)
        if entry.target is not None:
            pending.add(entry.target)
    if pending:
        raise ScriptFailure("delegation has no earlier source")
