"""Check fixed-width address fields with OP_UNPACK and supplied byte strings."""

from dataclasses import replace

from inline_repeat import Counter

from compact_fips205 import (
    bottom, compile_verifier as compile_compact, initial_names as compact_names,
    initial_stack as compact_stack,
    numfield, repeat,
)


def checked_slice(offset, width, size, *, load=None):
    """Consume a source, check the next witness field, and leave that field.

    The three persistent bottom items precede the hints in execution order.
    Compare at most sixteen bits at a time to stay inside OP_UNPACK's bounds.
    """
    field = bottom(3, remove=True) if load is None else load
    body = [field, "SIZE", size, "NUMEQUALVERIFY"]
    pad = size * 8 - width
    for i in range(0, pad, 16):
        body.extend(("DUP", numfield(i, min(16, pad - i)), 0, "NUMEQUALVERIFY"))

    whole, tail = divmod(width, 16)
    for start, bits, count in ((0, 16, whole), (whole * 16, tail, 1)):
        if not bits or not count:
            continue
        # Compare the two vectors from their last elements to their first.
        # ROLL's argument decreases after each pair leaves the main stack.
        compare = ((1, "ROLL", "NUMEQUALVERIFY") if count == 1 else
                   repeat(count, count, Counter(), "SUB", "ROLL", "NUMEQUALVERIFY"))
        body.extend(("DUP", numfield(pad + start, bits, count),
                     count + 1, "PICK", numfield(offset + start, bits, count), compare))
    body.extend(("SWAP", "DROP"))
    return body


def hint_names():
    return ("hmsg_seed", "first_keypair", "first_tree", *(
        name for i in range(7) for name in (f"keypair_after_{i}", f"tree_after_{i}")
    ), "public_root")


def initial_names():
    names = compact_names()
    return names[:3] + hint_names() + names[3:]


def compile_verifier(public_key, *, path_body=None, chain_body=None):
    compiled = compile_compact(public_key, extract=checked_slice,
                               path_body=path_body, chain_body=chain_body)
    return replace(compiled, initial_names=initial_names())


def initial_stack(trace, public_key):
    base = compact_stack(trace, public_key)
    hints = [public_key[:16], trace.keypair_addresses[0], trace.tree_addresses[0]]
    for tree in trace.tree_addresses:
        index = int.from_bytes(tree, "big")
        hints.extend(((index & 511).to_bytes(4, "big"), (index >> 9).to_bytes(8, "big")))
    hints.append(public_key[16:])
    return (*base[:3], *hints, *base[3:])
