"""Compile the complete SHA2-128s verifier using bounded indexed hashes."""

from hashlib import sha256

from composable_fips205 import CompiledFips205, PURE_PREFIX
from inline_repeat import Counter, Literal, Repeat, encode, expand
from script_vm import encode_script


def records(*items):
    """Compile Script instructions interspersed with static codec records."""
    result = []
    for item in items:
        if isinstance(item, (tuple, list)):
            result.extend(records(*item))
        elif isinstance(item, (Literal, Repeat, Counter)):
            result.append(item)
        else:
            result.append(Literal(encode_script([item])))
    return result


def repeat(n, *body):
    return Repeat(n, tuple(records(*body)))


def bottom(index, *, remove=False):
    return ("DEPTH", index + 1, "SUB", "ROLL" if remove else "PICK")


def key_fields(public_key):
    if len(public_key) != 32:
        raise ValueError("expected a 32-byte public key")
    return public_key[:16] + bytes(48), public_key + PURE_PREFIX


def field(offset, bits, size):
    return (offset, bits, size, "BITSLICE")


def numfield(offset, width, count=1):
    return (offset, width, count, 0, "UNPACK")


def initialize(public_key, extract):
    return (
        bottom(0), bottom(1), "SIZE", 64, "NUMEQUALVERIFY",
        2, 32, "SHA256V", sha256(b"".join(key_fields(public_key))).digest(), "EQUALVERIFY",
        "SIZE", 16, "NUMEQUALVERIFY", "DUP",
        bottom(1), 0, "PUSHSIGHASH", 3, 32, "SHA256V",
        (bottom(0), extract(0, 128, 16)), "SWAP", bytes(4), 4, 30, "SHA256V",
        bottom(2), "EQUALVERIFY",
        bottom(2), extract(231, 9, 4), "TOALTSTACK",
        bottom(2), extract(170, 54, 8), "TOALTSTACK",
    )


def layer_byte():
    # OP_SIZE is canonical false for the zero counter and true for 1..6.
    return (Counter(), "SIZE", "NOTIF", "DROP", b"\x00", "ENDIF")


def prefix(kind, layer):
    return (bottom(0), layer_byte() if layer else b"\x00",
            "FROMALTSTACK", "FROMALTSTACK", "2DUP", "TOALTSTACK", "TOALTSTACK",
            bytes([kind]), "SWAP")


def fors_index(digest):
    """Compute the absolute FORS leaf index for the descending loop."""
    return (
        13, Counter(), "SUB",
        "DUP", repeat(12, "DUP", "ADD"), "SWAP",
        # Multiply the tree ordinal by 12 to locate its digest field.
        "DUP", "ADD", "DUP", "ADD", "DUP", "DUP", "ADD", "ADD",
        digest, "SWAP", 12, 1, 0, "UNPACK", "ADD",
    )


def wots_digits():
    # The checksum hint encodes three big-endian nibbles and a zero pad.
    # Check its numeric value against 480 minus the message nibble sum.
    return (
        "SWAP", "TOALTSTACK", numfield(0, 4, 32),
        0, repeat(32, Counter(), 1, "ADD", "PICK", "ADD"),
        480, "SWAP", "SUB", "FROMALTSTACK", "SIZE", 2, "NUMEQUALVERIFY",
        "DUP", "TOALTSTACK", numfield(0, 12), "NUMEQUALVERIFY",
        "FROMALTSTACK", numfield(0, 4, 4), 0, "NUMEQUALVERIFY",
    )


def compile_verifier(public_key, *, path_body=None, chain_body=None, extract=field):
    def path(depth, leaf_hash):
        if path_body:
            return path_body(depth, leaf_hash, 5)
        return (depth, 4, 16, int(leaf_hash), 5, "SHA256V_PATH")

    chains = chain_body(5) if chain_body else (35, 15, 4, 16, 5, "SHA256V_CHAINS")

    # Process FORS trees in descending order so the altstack returns their
    # roots in FIPS order for T_14. Each tree consumes its own 13 items.
    tree = (
        prefix(3, False), fors_index(bottom(2)), path(12, True),
        "FROMALTSTACK", "FROMALTSTACK", "ROT",
        "TOALTSTACK", "TOALTSTACK", "TOALTSTACK",
    )

    # The two top altstack entries hold the 4-byte keypair and 8-byte tree.
    # Each XMSS step derives its successor directly from the current tree.
    xmss_path = (
        bottom(0), layer_byte(), "FROMALTSTACK", "FROMALTSTACK",
        "OVER", "DUP", extract(55, 9, 4), "TOALTSTACK",
        extract(0, 55, 8), "TOALTSTACK",
        b"\x02", "SWAP", bytes(4), "SWAP", numfield(23, 9), path(9, False),
    )
    layer = (
        wots_digits(), prefix(0, True), chains,
        prefix(1, True), bytes(8),
        repeat(35, 40, "ROLL"), 41, 16, "SHA256V", xmss_path,
    )
    program = records(
        initialize(public_key, extract), repeat(14, tree),
        "FROMALTSTACK", "FROMALTSTACK", bottom(0), b"\x00", 3, "PICK",
        b"\x04", 4, "PICK", bytes(8), repeat(14, "FROMALTSTACK"), 20, 16, "SHA256V",
        "ROT", "ROT", "TOALTSTACK", "TOALTSTACK", repeat(7, layer),
        bottom(1), extract(128, 128, 16), "EQUALVERIFY", "2DROP", "DROP", 1,
    )
    encoded = encode(program)
    return CompiledFips205(encoded, expand(encoded, 4_000_000), initial_names())


def initial_names():
    names = ["seedpad", "header", "digest"]
    for layer in reversed(range(7)):
        start = 183 + 44 * layer
        names.extend(f"sig_{start + 35 + j}" for j in reversed(range(9)))
        names.extend(f"sig_{start + j}" for j in range(35))
        names.append(f"checksum_{layer}")
    for tree in range(14):
        start = 1 + 13 * tree
        names.extend(f"sig_{start + j}" for j in reversed(range(13)))
    names.append("sig_0")
    return tuple(names)


def initial_stack(trace, public_key):
    seedpad, header = key_fields(public_key)
    values = {"seedpad": seedpad, "header": header, "digest": trace.digest}
    for layer in range(7):
        values[f"checksum_{layer}"] = trace.checksum_bytes[layer]
    values.update((f"sig_{i}", v) for i, v in enumerate(trace.signature_parts))
    return tuple(values[name] for name in initial_names())
