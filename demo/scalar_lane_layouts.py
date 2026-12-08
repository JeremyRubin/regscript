"""Full FIPS compiler variants using single-state chains and packed addresses."""

from compact_fips205 import bottom, records, repeat
import compact_fips205_hints as selected
from scalar_chain import one_chain_at_a_time


def literal_lanes(k):
    """Emit each 4-byte lane address in Script; leave the seven-layer loop compact."""
    body = []
    for lane in reversed(range(35)):
        # The innermost digit is immediately below the persistent prefix.
        # Moving it leaves its matching state underneath the remaining digits.
        body.extend(records(
            k, "ROLL", k + lane + 1, "ROLL", "SWAP", repeat(k, k + 1, "PICK"),
            lane.to_bytes(4, "big"), 15, 4, 16, k + 1, "SHA256V_CHAIN", "TOALTSTACK",
        ))
    return records(body, repeat(k, "DROP"), repeat(35, "FROMALTSTACK"))


def checked_address_chain(k):
    """Pack the final four prefix fields, then run the existing scalar loop."""
    # Four raw fields (1 + 8 + 1 + 4 bytes) consume one preimage segment
    # after their concatenation is checked against the supplied 14 bytes.
    # The 64-byte padded public seed stays on the stack as a separate item.
    return records(
        4, 32, "SHA256V", bottom(3, remove=True), "SIZE", 14, "NUMEQUALVERIFY",
        "DUP", "SHA256", "ROT", "EQUALVERIFY", one_chain_at_a_time(k - 3),
    )


def address_hint_stack(trace, public_key):
    """Place each indexed WOTS address immediately before its successor hints."""
    starts = {
        f"keypair_after_{layer}": bytes([layer]) + tree + b"\x00" + keypair
        for layer, (tree, keypair) in enumerate(zip(trace.tree_addresses, trace.keypair_addresses,
                                                    strict=True))
    }
    stack = []
    for name, item in zip(selected.initial_names(), selected.initial_stack(trace, public_key), strict=True):
        if name in starts:
            stack.append(starts[name])
        stack.append(item)
    return tuple(stack)
