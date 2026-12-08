"""Compile the compact Bitcoin FIPS verifier with its Merkle paths in Script."""

import compact_fips205
import compact_fips205_hints
from inline_repeat import Counter, Literal, Repeat
from script_vm import encode_script


def _code(*instructions):
    return Literal(encode_script(instructions))


def inline_path(depth, hash_leaf, k, *, check_indices=False):
    """Consume siblings, a packed prefix, a BE2 index, a node, a prefix, an index."""
    # Bias yields LE(index) with at least two bytes. Extract all direction
    # bits at once and transfer them in reverse so the low bit comes off first.
    code = [
        _code("DUP", 65536, "ADD", 0, 1, depth, 1, "UNPACK"),
        Repeat(depth, (_code("TOALTSTACK"),)),
        # Check the packed copy against every prefix segment and the raw
        # index against the number independently derived from H_msg.
        _code("TOALTSTACK", k, 32, "SHA256V", 3, "PICK", "SHA256", "EQUALVERIFY",
              1, "PICK", "SIZE", 2, "NUMEQUALVERIFY", 0, 16, 1, 0, "UNPACK",
              "FROMALTSTACK", "NUMEQUALVERIFY", "SIZE", 16, "NUMEQUALVERIFY"),
    ]
    if hash_leaf:
        code.append(_code(2, "PICK", bytes(6), 3, "PICK",
                          3, "ROLL", 4, 16, "SHA256V"))
    # Stack invariant: unused siblings, packed prefix, BE2 leaf index, node.
    # Each height 1..12 fits in a positive one-byte ScriptNum. Stream the
    # three leading zero bytes of the BE4 height as their own segment.
    if check_indices:
        # A two-byte witness field is adjacent to the sibling. Compare it
        # to the high (16-height) bits of the authenticated leaf index.
        address = (
            _code(3, "ROLL", "SIZE", 2, "NUMEQUALVERIFY", "DUP",
                  0, 16, 1, 0, "UNPACK", 3, "PICK", 0, 15), Counter(),
            _code("SUB", 1, 0, "UNPACK", "NUMEQUALVERIFY",
                  3, "PICK", bytes(3)), Counter(),
            _code(1, "ADD", bytes(2), 4, "ROLL", 5, "ROLL", 8, "ROLL"),
        )
        parts = 7
    else:
        address = (_code(2, "PICK", bytes(3)), Counter(),
                   _code(1, "ADD", 4, "PICK", 0, 15), Counter(),
                   _code("SUB", 4, "BITSLICE", 4, "ROLL", 7, "ROLL"))
        parts = 6
    code.extend([
        Repeat(depth, (*address, _code("SIZE", 16, "NUMEQUALVERIFY", "FROMALTSTACK",
                                       "IF", "SWAP", "ENDIF", parts, 16, "SHA256V"))),
        _code("TOALTSTACK", "2DROP", "FROMALTSTACK"),
    ])
    return code


def path_stack(trace, public_key, *, check_indices=False):
    """Supply the prefix and absolute index immediately below each path node."""
    extras = {}
    parents = {}
    for tree, leaf in enumerate(trace.fors_indices):
        index = (tree << 12) | leaf
        for h in range(1, 13):
            parents[f"sig_{1 + 13 * tree + h}"] = (index >> h).to_bytes(2, "big")
        extras[f"sig_{1 + 13 * tree}"] = (
            public_key[:16] + bytes(49) + trace.tree_addresses[0]
            + bytes([3]) + trace.keypair_addresses[0],
            index.to_bytes(2, "big"),
        )
    for layer, keypair in enumerate(trace.keypair_addresses):
        index = int.from_bytes(keypair, "big")
        for h in range(1, 10):
            parents[f"sig_{183 + 44 * layer + 34 + h}"] = (index >> h).to_bytes(2, "big")
        extras[f"sig_{183 + 44 * layer}"] = (
            public_key[:16] + bytes(48) + bytes([layer]) + trace.tree_addresses[layer]
            + bytes([2]) + bytes(4), keypair[-2:],
        )
    stack = []
    base = compact_fips205_hints if check_indices else compact_fips205
    for name, item in zip(base.initial_names(), base.initial_stack(trace, public_key)):
        stack.extend(extras.get(name, ()))
        stack.append(item)
        if check_indices and name in parents:
            stack.append(parents[name])
    return tuple(stack)


def inline_path_hints(depth, hash_leaf, k):
    return inline_path(depth, hash_leaf, k, check_indices=True)


def path_stack_hints(trace, public_key):
    return path_stack(trace, public_key, check_indices=True)


def inline_chains(k):
    """Compute the 35 WOTS+ endpoints using ordinary SHA256V instructions."""
    # The stack has the 35 states, then digits, then the common prefix.
    # Processing the highest lane first keeps the next digit immediately
    # below that prefix. Endpoints are popped from the altstack in order.
    round_body = (
        _code(2, "PICK"), Counter(), _code("LESSTHANOREQUAL", "IF"),
        Repeat(k, (_code(k + 2, "PICK"),)),
        _code(k + 1, "PICK", 256), Counter(),
        _code("ADD", 0, 8, 4, "BITSLICE", k + 2, "ROLL",
              k + 3, 16, "SHA256V", "ENDIF"),
    )
    lane_body = (
        _code(k, "ROLL", k + 35), Counter(), _code("SUB", "ROLL", "SIZE",
                    16, "NUMEQUALVERIFY", 256 + 34), Counter(),
        _code("SUB", 0, 8, 4, "BITSLICE", "SWAP"),
        Repeat(15, round_body), _code("TOALTSTACK", "2DROP"),
    )
    return [Repeat(35, lane_body), Repeat(k, (_code("DROP"),)),
            Repeat(35, (_code("FROMALTSTACK"),))]


def inline_chains_raw(k):
    """Derive BE4 lane and step fields using only existing Script operations.

    Both counters are in 0..34. A positive counter is already one raw byte
    on the stack. Replace the empty encoding of zero with a single zero
    byte and supply each counter's three leading zero bytes to SHA256V.
    """
    byte_zero = _code("SIZE", "NOTIF", "DROP", b"\x00", "ENDIF")
    round_body = (
        _code(2, "PICK"), Counter(), _code("LESSTHANOREQUAL", "IF"),
        Repeat(k, (_code(k + 2, "PICK"),)),
        _code(bytes(3), k + 2, "PICK", bytes(3)), Counter(), byte_zero,
        _code(k + 4, "ROLL", k + 5, 16, "SHA256V", "ENDIF"),
    )
    lane_body = (
        _code(k, "ROLL", k + 35), Counter(), _code("SUB", "ROLL", "SIZE",
              16, "NUMEQUALVERIFY", 34), Counter(), _code("SUB"), byte_zero,
        _code("SWAP"), Repeat(15, round_body), _code("TOALTSTACK", "2DROP"),
    )
    return [Repeat(35, lane_body), Repeat(k, (_code("DROP"),)),
            Repeat(35, (_code("FROMALTSTACK"),))]
