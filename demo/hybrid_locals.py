"""Compile the compact SHA2-128s Script with fixed locals or a witness cursor."""

from enum import IntEnum
from hashlib import sha256

from compact_fips205 import (
    bottom, fors_index, key_fields, layer_byte, numfield, prefix, records, repeat, wots_digits,
)
import compact_fips205_hints as selected
from composable_fips205 import CompiledFips205
from inline_repeat import Literal, encode, expand
from script_vm import LOCAL_GET, LOCAL_SET


class Slot(IntEnum):
    SEEDPAD = 0
    HEADER = 1
    DIGEST = 2
    TREE = 3
    KEYPAIR = 4


def get(slot):
    return Literal(bytes((LOCAL_GET, slot)))


def put(slot):
    return Literal(bytes((LOCAL_SET, slot)))


def compile_verifier(public_key, *, use_locals=True, stream=None, stream_auxiliary=True):
    """A stream callback emits a size-checked read onto the ordinary main stack."""
    if not use_locals and stream is None:
        return selected.compile_verifier(public_key)

    def read(size):
        return stream(size) if stream else ()

    def meta(slot):
        return get(slot) if use_locals else bottom(slot)

    def extract(offset, width, size):
        if stream and stream_auxiliary:
            load = stream(size)
        else:
            # Moving the three metadata items to locals leaves hints at bottom.
            load = bottom(0 if use_locals else 3, remove=True)
        return selected.checked_slice(offset, width, size, load=load)

    start = []
    for slot, size in ((Slot.SEEDPAD, 64), (Slot.HEADER, 64), (Slot.DIGEST, 30)):
        if stream and stream_auxiliary:
            start.append(read(size))
        elif use_locals:
            start.append(bottom(0, remove=True))
        if use_locals:
            start.append(put(slot))

    commitment = sha256(b"".join(key_fields(public_key))).digest()
    initialize = (
        start, meta(Slot.SEEDPAD), meta(Slot.HEADER), "SIZE", 64, "NUMEQUALVERIFY",
        2, 32, "SHA256V", commitment, "EQUALVERIFY",
        read(16), "SIZE", 16, "NUMEQUALVERIFY", "DUP",
        meta(Slot.HEADER), 0, "PUSHSIGHASH", 3, 32, "SHA256V",
        meta(Slot.SEEDPAD), extract(0, 128, 16), "SWAP", bytes(4), 4, 30, "SHA256V",
        meta(Slot.DIGEST), "EQUALVERIFY",
        meta(Slot.DIGEST), extract(231, 9, 4), put(Slot.KEYPAIR) if use_locals else "TOALTSTACK",
        meta(Slot.DIGEST), extract(170, 54, 8), put(Slot.TREE) if use_locals else "TOALTSTACK",
    )

    def address(kind, *, layer=True):
        if not use_locals:
            return prefix(kind, layer)
        return (get(Slot.SEEDPAD), layer_byte() if layer else b"\x00",
                get(Slot.TREE), bytes([kind]), get(Slot.KEYPAIR))

    if use_locals:
        save_fors_root = ("TOALTSTACK",)
        forest_prefix = address(4, layer=False)
        restore_addresses = ()
        xmss = (
            get(Slot.SEEDPAD), layer_byte(), get(Slot.TREE), b"\x02", bytes(4),
            get(Slot.KEYPAIR), numfield(23, 9), 9, 4, 16, 0, 5, "SHA256V_PATH",
            get(Slot.TREE), "DUP", extract(55, 9, 4), put(Slot.KEYPAIR),
            extract(0, 55, 8), put(Slot.TREE),
        )
    else:
        # The current keypair and tree stay above the FORS roots on the altstack.
        save_fors_root = ("FROMALTSTACK", "FROMALTSTACK", "ROT",
                          "TOALTSTACK", "TOALTSTACK", "TOALTSTACK")
        forest_prefix = ("FROMALTSTACK", "FROMALTSTACK", bottom(0), b"\x00",
                         3, "PICK", b"\x04", 4, "PICK")
        restore_addresses = ("ROT", "ROT", "TOALTSTACK", "TOALTSTACK")
        xmss = (
            bottom(0), layer_byte(), "FROMALTSTACK", "FROMALTSTACK",
            "OVER", "DUP", extract(55, 9, 4), "TOALTSTACK",
            extract(0, 55, 8), "TOALTSTACK",
            b"\x02", "SWAP", bytes(4), "SWAP", numfield(23, 9),
            9, 4, 16, 0, 5, "SHA256V_PATH",
        )

    fors_inputs = repeat(13, read(16)) if stream else ()
    # Put this layer's nine siblings, 35 states and checksum below its message.
    layer_inputs = ()
    if stream:
        # A checksum already on the work stack moves aside with the message.
        save_checksum = () if stream_auxiliary else "TOALTSTACK"
        load_checksum = read(2) if stream_auxiliary else "FROMALTSTACK"
        layer_inputs = ("TOALTSTACK", save_checksum, repeat(44, read(16)),
                        load_checksum, "FROMALTSTACK")
    tree = (
        fors_inputs, address(3, layer=False), fors_index(meta(Slot.DIGEST)),
        12, 4, 16, 1, 5, "SHA256V_PATH", save_fors_root,
    )
    layer = (
        layer_inputs, wots_digits(), address(0), 35, 15, 4, 16, 5, "SHA256V_CHAINS",
        address(1), bytes(8), repeat(35, 40, "ROLL"), 41, 16, "SHA256V", xmss,
    )
    program = records(
        initialize, repeat(14, tree),
        forest_prefix, bytes(8), repeat(14, "FROMALTSTACK"), 20, 16, "SHA256V",
        restore_addresses, repeat(7, layer),
        meta(Slot.HEADER), extract(128, 128, 16), "EQUALVERIFY",
        () if use_locals else ("2DROP", "DROP"), 1,
    )
    encoded = encode(program)
    initial_names = selected.initial_names()
    if stream:
        initial_names = (() if stream_auxiliary else
                         tuple(name for name in initial_names if not name.startswith("sig_")))
    return CompiledFips205(encoded, expand(encoded, 4_000_000), initial_names)
