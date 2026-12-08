"""Compile an exact SHA2-128s verifier from SHA256V and UNPACK.

The witness uses 491 reverse-ordered 16-byte signature elements and
authenticated fixed-width address/checksum hints. Every hint is checked
against the committed public key, a Script constant, the transaction-derived
H_msg, or the WOTS checksum before use. The compiler emits a V_COMPRESSED
Script; physical witness bytes fund its decoded positions and work counter.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence

from inline_repeat import Literal, Repeat, encode
from script_vm import Instruction, encode_script


N = 16
FORS_TREES = 14
FORS_HEIGHT = 12
LAYERS = 7
XMSS_HEIGHT = 9
WOTS_CHAINS = 35
SIGNATURE_ITEMS = 491
PURE_PREFIX = b"\x00\x1eBitcoin/P2MR/SLH-DSA-SHA2-128s"
ZERO4 = bytes(4)
ZERO8 = bytes(8)
ZERO48 = bytes(48)


def _raw32(value: int) -> bytes:
    return value.to_bytes(4, "big")


def _sig_name(index: int) -> str:
    return f"sig_{index}"


def _fors_hint(i: int, height: int) -> str:
    return f"fors_idx_{i}_{height}"


def _xmss_hint(layer: int, height: int) -> str:
    return f"xmss_idx_{layer}_{height}"


def _leaf_offset(layer: int) -> int:
    return 231 if layer == 0 else 224 - 9 * layer


def initial_names() -> tuple[str, ...]:
    """Main-stack order of the physical witness arguments, bottom first."""
    names = ["seed_hint", "zero48_hint"]
    names += [f"tree_{i}" for i in range(LAYERS - 1)]
    names += [f"keypair_{i}" for i in range(LAYERS)]
    names += [f"checksum_{i}" for i in range(LAYERS)]
    names += [
        _fors_hint(i, h)
        for i in range(FORS_TREES)
        for h in range(FORS_HEIGHT + 1)
    ]
    names += [
        _xmss_hint(layer, h)
        for layer in range(LAYERS)
        for h in range(1, XMSS_HEIGHT + 1)
    ]
    names += [_sig_name(i) for i in reversed(range(SIGNATURE_ITEMS))]
    assert len(names) == 758
    return tuple(names)


@dataclass(frozen=True)
class CompiledFips205:
    encoded_script: bytes
    expanded_script: bytes
    initial_names: tuple[str, ...]


def _compress_script(expanded: bytes) -> bytes:
    """Compress the repeated 48-zero SHA2 padding push byte for byte."""
    zero_push = bytes([48]) + ZERO48
    parts = expanded.split(zero_push)
    records: list[Literal | Repeat] = []
    for index, part in enumerate(parts):
        if part:
            records.append(Literal(part))
        if index + 1 < len(parts):
            records.append(Literal(bytes([48])))
            records.append(Repeat(48, (Literal(b"\x00"),)))
    return encode(records)


class Builder:
    """Emit Script while tracking the main and alt stacks by unique names."""

    def __init__(self, initial: Sequence[str]):
        self.instructions: list[Instruction] = []
        self.stack = list(initial)
        self.alt: list[str] = []
        self.serial = 0

    def name(self, prefix: str) -> str:
        self.serial += 1
        return f"{prefix}_{self.serial}"

    def push(self, value: bytes | int, prefix: str = "literal") -> str:
        name = self.name(prefix)
        self.instructions.append(value)
        self.stack.append(name)
        return name

    def pick(self, name: str) -> str:
        depth = len(self.stack) - 1 - self.stack.index(name)
        self.instructions.extend((depth, "PICK"))
        copy = self.name(f"copy_{name}")
        self.stack.append(copy)
        return copy

    def roll(self, name: str) -> str:
        depth = len(self.stack) - 1 - self.stack.index(name)
        if depth:
            self.instructions.extend((depth, "ROLL"))
            self.stack.append(self.stack.pop(-1 - depth))
        return name

    def drop(self) -> None:
        self.instructions.append("DROP")
        self.stack.pop()

    def dup(self) -> str:
        self.instructions.append("DUP")
        copy = self.name(f"copy_{self.stack[-1]}")
        self.stack.append(copy)
        return copy

    def swap(self) -> None:
        self.instructions.append("SWAP")
        self.stack[-2:] = self.stack[-2:][::-1]

    def to_alt(self) -> None:
        self.instructions.append("TOALTSTACK")
        self.alt.append(self.stack.pop())

    def from_alt(self) -> str:
        self.instructions.append("FROMALTSTACK")
        value = self.alt.pop()
        self.stack.append(value)
        return value

    def binary(self, opcode: str, prefix: str = "number") -> str:
        self.instructions.append(opcode)
        self.stack.pop()
        self.stack.pop()
        result = self.name(prefix)
        self.stack.append(result)
        return result

    def numequalverify(self) -> None:
        self.instructions.append("NUMEQUALVERIFY")
        self.stack.pop()
        self.stack.pop()

    def size_top(self, size: int) -> None:
        self.instructions.extend(("SIZE", size, "NUMEQUALVERIFY"))

    def sha(self, count: int, result_length: int, prefix: str) -> str:
        self.instructions.extend((count, result_length, "SHA256V"))
        del self.stack[-count:]
        result = self.name(prefix)
        self.stack.append(result)
        return result

    def unpack(
        self, bit_offset: int, bit_width: int, count: int = 1
    ) -> tuple[str, ...]:
        self.instructions.extend(
            (bit_offset, bit_width, count, 0, "UNPACK")
        )
        self.stack.pop()
        names = tuple(self.name("symbol") for _ in range(count))
        self.stack.extend(names)
        return names

    def digest_copy(self) -> str:
        assert len(self.alt) == 1
        self.from_alt()
        self.dup()
        self.to_alt()
        return self.stack[-1]

    def digest_symbol(self, bit_offset: int, width: int) -> str:
        self.digest_copy()
        return self.unpack(bit_offset, width)[0]

    def verify_size(self, name: str, size: int) -> None:
        self.pick(name)
        self.size_top(size)
        self.drop()

    def check_raw_zero_bits(self, name: str, offset: int, count: int) -> None:
        while count:
            width = min(count, 16)
            self.pick(name)
            self.unpack(offset, width)
            self.push(0)
            self.numequalverify()
            offset += width
            count -= width

    def check_tree(self, layer: int) -> None:
        name = f"tree_{layer}"
        self.verify_size(name, 8)
        leading = 10 + 9 * layer
        self.check_raw_zero_bits(name, 0, leading)
        for part in range(6 - layer):
            self.pick(name)
            self.unpack(leading + 9 * part, 9)
            self.digest_symbol(170 + 9 * part, 9)
            self.numequalverify()

    def check_keypair(self, layer: int) -> None:
        name = f"keypair_{layer}"
        self.verify_size(name, 4)
        self.check_raw_zero_bits(name, 0, 16)
        self.pick(name)
        self.unpack(16, 16)
        self.digest_symbol(_leaf_offset(layer), 9)
        self.numequalverify()

    def check_index(self, name: str, offset: int | None, width: int, base: int) -> None:
        """Check a raw four-byte address field against digest bits plus base."""
        self.verify_size(name, 4)
        self.pick(name)
        high, low = self.unpack(0, 16, 2)
        assert self.stack[-2:] == [high, low]
        if width:
            assert offset is not None
            self.digest_symbol(offset, width)
            if base:
                self.push(base)
                self.binary("ADD")
        else:
            self.push(base)
        self.numequalverify()  # low 16 bits
        self.push(0)
        self.numequalverify()  # high 16 bits

    def header(self, layer: int, kind: int, first: bytes, second: bytes | str) -> None:
        """Push the eight prefix fields of a FIPS addressed hash."""
        self.pick("seed_hint")
        self.pick("zero48_hint")
        self.push(bytes([layer]), "layer")
        if layer == LAYERS - 1:
            self.push(ZERO8, "tree")
        else:
            self.pick(f"tree_{layer}")
        self.push(bytes([kind]), "kind")
        if kind == 2:
            self.push(ZERO4, "zero_keypair")
        else:
            self.pick(f"keypair_{layer}")
        self.push(first, "address_first")
        if isinstance(second, bytes):
            self.push(second, "address_second")
        else:
            self.roll(second)

    def path_parent(
        self, *, layer: int, kind: int, height: int,
        hint: str, node: str, auth: str, orientation_offset: int,
    ) -> str:
        self.header(layer, kind, _raw32(height), hint)
        self.roll(node)
        self.roll(auth)
        self.size_top(N)
        self.digest_symbol(orientation_offset, 1)
        self.instructions.append("IF")
        self.stack.pop()  # the bit
        self.instructions.extend(("SWAP", "ENDIF"))
        return self.sha(10, N, "parent")

    def double_top(self, times: int) -> None:
        for _ in range(times):
            self.dup()
            self.binary("ADD")

    def checksum_digits(self, layer: int, message: str) -> list[str]:
        self.pick(message)
        message_digits = list(self.unpack(0, 4, 32))
        hint = f"checksum_{layer}"
        self.roll(hint)
        self.size_top(2)
        self.dup()
        checksum_digits = list(self.unpack(0, 4, 4))
        self.roll(checksum_digits.pop())
        self.push(0)
        self.numequalverify()

        self.push(0, "sum")
        for digit in message_digits:
            self.pick(digit)
            self.push(15)
            self.swap()
            self.binary("SUB")
            self.binary("ADD")

        self.pick(checksum_digits[0])
        self.double_top(8)
        self.pick(checksum_digits[1])
        self.double_top(4)
        self.binary("ADD")
        self.pick(checksum_digits[2])
        self.binary("ADD")
        self.numequalverify()
        self.roll(hint)
        self.drop()
        return message_digits + checksum_digits

    def wots_chain(self, layer: int, chain: int, digit: str, state: str) -> str:
        self.roll(state)
        self.size_top(N)
        for step in range(15):
            self.pick(digit)
            self.push(step)
            self.binary("LESSTHANOREQUAL", "condition")
            self.instructions.append("IF")
            self.stack.pop()
            self.header(layer, 0, _raw32(chain), _raw32(step))
            self.roll(state)
            new_state = self.sha(9, N, "chain")
            self.instructions.append("ENDIF")
            self.stack[-1] = new_state
            state = new_state
        return state

    def hmsg(self) -> None:
        assert self.stack[-1] == _sig_name(0)
        self.size_top(N)
        self.dup()
        self.push(self.seed)
        self.push(self.root)
        self.push(PURE_PREFIX)
        self.push(0)
        self.instructions.append("PUSHSIGHASH")
        self.stack.pop()
        self.stack.append(self.name("sighash"))
        self.sha(5, 32, "hmsg_inner")
        self.to_alt()
        self.push(self.seed)
        self.from_alt()
        self.push(ZERO4)
        self.sha(4, 30, "hmsg")
        self.to_alt()

    def build(self, public_key: bytes) -> CompiledFips205:
        if len(public_key) != 32:
            raise ValueError("FIPS 205 public key must be 32 bytes")
        self.seed, self.root = public_key[:16], public_key[16:]
        self.hmsg()
        self.pick("seed_hint")
        self.push(self.seed)
        self.instructions.append("EQUALVERIFY")
        del self.stack[-2:]
        self.pick("zero48_hint")
        self.push(ZERO48)
        self.instructions.append("EQUALVERIFY")
        del self.stack[-2:]
        for layer in range(LAYERS - 1):
            self.check_tree(layer)
        for layer in range(LAYERS):
            self.check_keypair(layer)

        fors_roots = []
        for tree in range(FORS_TREES):
            leaf_hint = _fors_hint(tree, 0)
            self.check_index(leaf_hint, 12 * tree, 12, tree << 12)
            self.header(0, 3, ZERO4, leaf_hint)
            sk = _sig_name(1 + 13 * tree)
            self.roll(sk)
            self.size_top(N)
            node = self.sha(9, N, "fors_leaf")
            for path in range(FORS_HEIGHT):
                height = path + 1
                hint = _fors_hint(tree, height)
                width = FORS_HEIGHT - height
                self.check_index(
                    hint, 12 * tree if width else None,
                    width, tree << width,
                )
                auth = _sig_name(2 + 13 * tree + path)
                node = self.path_parent(
                    layer=0, kind=3, height=height, hint=hint,
                    node=node, auth=auth,
                    orientation_offset=12 * tree + 11 - path,
                )
            fors_roots.append(node)

        self.header(0, 4, ZERO4, ZERO4)
        for root in fors_roots:
            self.roll(root)
        message = self.sha(22, N, "fors_public_key")

        for layer in range(LAYERS):
            digits = self.checksum_digits(layer, message)
            endpoints = []
            for chain in range(WOTS_CHAINS):
                sig_index = 183 + 44 * layer + chain
                endpoints.append(self.wots_chain(
                    layer, chain, digits[chain], _sig_name(sig_index)
                ))
            self.header(layer, 1, ZERO4, ZERO4)
            for endpoint in endpoints:
                self.roll(endpoint)
            node = self.sha(43, N, "wots_public_key")
            for digit in digits:
                self.roll(digit)
                self.drop()
            self.roll(message)
            self.drop()

            for path in range(XMSS_HEIGHT):
                height = path + 1
                hint = _xmss_hint(layer, height)
                width = XMSS_HEIGHT - height
                self.check_index(
                    hint, _leaf_offset(layer) if width else None,
                    width, 0,
                )
                auth = _sig_name(183 + 44 * layer + WOTS_CHAINS + path)
                node = self.path_parent(
                    layer=layer, kind=2, height=height,
                    hint=hint, node=node, auth=auth,
                    orientation_offset=_leaf_offset(layer) + 8 - path,
                )
            if layer < LAYERS - 1:
                self.roll(f"tree_{layer}")
                self.drop()
            self.roll(f"keypair_{layer}")
            self.drop()
            message = node

        self.roll(message)
        self.push(self.root)
        self.binary("EQUAL", "accepted")
        self.roll("seed_hint")
        self.drop()
        self.roll("zero48_hint")
        self.drop()
        self.from_alt()
        self.drop()
        assert self.alt == []
        assert len(self.stack) == 1
        expanded = encode_script(self.instructions)
        return CompiledFips205(
            _compress_script(expanded), expanded, initial_names()
        )


def compile_verifier(public_key: bytes) -> CompiledFips205:
    return Builder(initial_names()).build(public_key)


def initial_stack(trace: object, public_key: bytes) -> tuple[bytes, ...]:
    """Map an independent FIPS trace to the compiler's witness argument order."""
    if len(public_key) != 32:
        raise ValueError("FIPS 205 public key must be 32 bytes")
    values: list[bytes] = [public_key[:16], ZERO48]
    values.extend(trace.tree_addresses[:LAYERS - 1])
    values.extend(trace.keypair_addresses)
    values.extend(trace.checksum_bytes)
    values.extend(value for tree in trace.fors_node_indices for value in tree)
    values.extend(value for layer in trace.xmss_node_indices for value in layer)
    values.extend(reversed(trace.signature_parts))
    if len(values) != len(initial_names()):
        raise ValueError("FIPS trace has the wrong number of witness items")
    return tuple(values)
