"""Forward decoding with a witness-supplied page replacement schedule."""

from script_vm import ScriptFailure


PAGE_BYTES = 2048
SLOTS = 64


def _page_count(size):
    return (size + PAGE_BYTES - 1) // PAGE_BYTES


def schedule_size(size):
    return (6 * max(0, _page_count(size) - SLOTS) + 7) // 8


def _pack(choices):
    tape = bytearray()
    buffer = bits = 0
    for slot in choices:
        buffer |= slot << bits
        bits += 6
        if bits >= 8:
            tape.append(buffer & 255)
            buffer >>= 8
            bits -= 8
    if bits:
        tape.append(buffer)
    return bytes(tape)


def fifo_schedule(size):
    """Keep the last 64 pages while discovering Zstd match dependencies."""
    return _pack(page % SLOTS for page in range(SLOTS, _page_count(size)))


class _PageReads:
    def __init__(self, size):
        self.size = size
        self.frontier = 0

    def touch(self, offset):
        """Execution can go backwards while the decoder only moves forward."""
        if not 0 <= offset < self.size:
            raise ScriptFailure("page read outside program")
        page = offset // PAGE_BYTES
        self.frontier = max(self.frontier, page)
        self._require(page, self.frontier)

    def check_match(self, out_start, length, distance):
        """Check a range-validated match independently of the VM frontier."""
        source = out_start - distance
        stop = source + length
        while source < stop:
            page = source // PAGE_BYTES
            source = min(stop, (page + 1) * PAGE_BYTES)
            # Destinations advance in order, even in an overlapping copy.
            # The last byte copied from this page determines its last use.
            self._require(page, (source - 1 + distance) // PAGE_BYTES)


class PageSchedule(_PageReads):
    """Check the supplied slots against both match sources and VM reads."""
    def __init__(self, size, tape):
        super().__init__(size)
        if len(tape) != schedule_size(size):
            raise ScriptFailure("invalid page schedule length")
        count = _page_count(size)
        self.expiry = [count - 1] * count
        resident = list(range(SLOTS))
        buffer = bits = pos = 0
        for page in range(SLOTS, count):
            if bits < 6:
                buffer |= tape[pos] << bits
                pos += 1
                bits += 8
            slot = buffer & 63
            buffer >>= 6
            bits -= 6
            # Reuse happens before the new page's first byte is produced.
            self.expiry[resident[slot]] = page - 1
            resident[slot] = page
        if buffer:
            raise ScriptFailure("nonzero page schedule padding")

    def _require(self, page, frontier):
        if self.expiry[page] < frontier:
            raise ScriptFailure("read of overwritten page")


class PagePlan(_PageReads):
    """Compute the shortest required lifetime of every page for one spend."""
    def __init__(self, size):
        super().__init__(size)
        self.expiry = list(range(_page_count(size)))

    def _require(self, page, frontier):
        self.expiry[page] = max(self.expiry[page], frontier)

    def encode(self):
        """Choose the lowest expired slot, or return None if all are live."""
        resident = list(range(SLOTS))
        choices = []
        for page in range(SLOTS, len(self.expiry)):
            slot = next((i for i, old in enumerate(resident) if self.expiry[old] < page), None)
            if slot is None:
                return None
            resident[slot] = page
            choices.append(slot)
        return _pack(choices)
