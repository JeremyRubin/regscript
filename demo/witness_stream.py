"""Forward-only access to Register Script witness bytes."""

from collections.abc import Sequence


PAGE_BYTES = 240
MAX_PAGES = 1000


class WitnessStreamError(ValueError):
    """The witness stream cannot satisfy the verifier's reads."""


def pack_stream(data: bytes) -> tuple[bytes]:
    """Frame the sole argument of an executing register leaf, including an empty stream."""
    return (data,)


def pack_pages(data: bytes) -> tuple[bytes, ...]:
    """Frame a stream for the archived 240-byte-page experiments."""
    if len(data) > PAGE_BYTES * MAX_PAGES:
        raise ValueError("witness stream exceeds page limit")
    return tuple(data[i:i + PAGE_BYTES] for i in range(0, len(data), PAGE_BYTES))


def read_cost(size: int) -> int:
    if not 1 <= size <= 520:
        raise WitnessStreamError("witness read must be between 1 and 520 bytes")
    return 1 + (size + 31) // 32


class WitnessStream:
    def __init__(self, data: bytes):
        self._data = bytes(data)
        self._position = 0

    @classmethod
    def from_pages(cls, pages: Sequence[bytes]):
        """Decode the bounded page layout on an archived research leaf."""
        if len(pages) > MAX_PAGES:
            raise WitnessStreamError("witness stream exceeds page limit")
        if pages and (not 1 <= len(pages[-1]) <= PAGE_BYTES
                      or any(len(page) != PAGE_BYTES for page in pages[:-1])):
            raise WitnessStreamError("noncanonical witness pages")
        return cls(b"".join(pages))

    def read(self, size: int) -> bytes:
        if not 1 <= size <= 520:
            raise WitnessStreamError("witness read must be between 1 and 520 bytes")
        start = self._position
        end = start + size
        if end > len(self._data):
            raise WitnessStreamError("witness stream exhausted")
        self._position = end
        return self._data[start:end]

    def argument_size(self) -> int:
        """Read the canonical CompactSize length of a 0..520-byte argument."""
        first = self.read(1)[0]
        if first < 253:
            return first
        if first == 253:
            size = int.from_bytes(self.read(2), "little")
            if 253 <= size <= 520:
                return size
        raise WitnessStreamError("invalid register argument length")

    def compact_word(self) -> int:
        """Consume one canonical Bitcoin CompactSize integer over the full uint64 range."""
        first = self.read(1)[0]
        if first < 253:
            return first
        width = 2 << (first - 253)
        value = int.from_bytes(self.read(width), "little")
        if value < {2: 253, 4: 1 << 16, 8: 1 << 32}[width]:
            raise WitnessStreamError("nonminimal CompactSize integer")
        return value

    def finish(self) -> None:
        if self._position != len(self._data):
            raise WitnessStreamError("unconsumed witness stream bytes")
