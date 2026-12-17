"""Convert trusted Zstd encoder output to and from the study body."""

from compression.zstd import CompressionParameter, compress

from inline_repeat import compact_size, read_compact_size
from page_schedule import PageSchedule, schedule_size

LIMIT = 4_000_000


def stock(program):
    """Use the entire resident buffer, or a 16 KiB window for P2."""
    window_log = 14 if schedule_size(len(program)) else 17
    return compress(program, options={CompressionParameter.compression_level: 20,
                                      CompressionParameter.window_log: window_log})


def _header(size):
    """Rebuild the sized, dictionary-free frame for this program length."""
    if not 1 <= size <= LIMIT:
        raise ValueError("invalid compact program length")
    # A single segment uses its content size as the window. Larger
    # frames carry window descriptor 0x20. Two-byte sizes have a bias.
    flag = 0 if size < 256 else 1 if size < 65792 else 2
    window = b"\x20" if schedule_size(size) else b""
    descriptor = (flag << 6) | (0 if window else 0x20)
    content_size = size - 256 if flag == 1 else size
    return b"\x28\xb5\x2f\xfd" + bytes([descriptor]) + window + content_size.to_bytes(1 << flag, "little")


def _block_header(length):
    # Bit 0 marks the final block, bits 1 and 2 encode compressed type 2.
    return ((length << 3) | 5).to_bytes(3, "little")


def pack(frame, size, tape=b""):
    """Return the body after the selector, or None for a raw fallback."""
    if not size:
        return None
    header = _header(size)
    if not frame.startswith(header):
        raise ValueError("unexpected Zstd frame header")
    PageSchedule(size, tape)
    blocks = frame[len(header):]
    if not tape:
        payload = blocks[3:]
        if not 0 < len(payload) <= size or blocks[:3] != _block_header(len(payload)):
            return None
        blocks = payload
    body = compact_size(size) + tape + blocks
    return body if blocks and len(body) < LIMIT else None


def restore(body):
    """Restore a stock frame for comparison. The C decoder checks the blocks."""
    size, start = read_compact_size(body, 0, len(body))
    header = _header(size)
    end = start + schedule_size(size)
    PageSchedule(size, body[start:end])
    blocks = body[end:]
    if not blocks or len(body) >= LIMIT:
        raise ValueError("invalid compact body length")
    if start == end:
        if len(blocks) > size:
            raise ValueError("compressed block exceeds window")
        blocks = _block_header(len(blocks)) + blocks
    return header + blocks
