"""Compact Zstd bodies, excluding the P2MR selector and witness accounting."""

import ctypes as C
from functools import cache
import os
from pathlib import Path
import shlex
import subprocess
from tempfile import TemporaryDirectory

from inline_repeat import compact_size, read_compact_size
from page_schedule import PAGE_BYTES, SLOTS, PagePlan, PageSchedule, fifo_schedule, schedule_size

LIMIT = 4_000_000
WHOLE_LIMIT = PAGE_BYTES * SLOTS
# z16.c checks sizeof(Z16Workspace) at compile time.
_Workspace = C.c_uint16 * (9216 // 2)
_Page = C.CFUNCTYPE(None, C.c_void_p, C.c_size_t, C.c_void_p, C.c_size_t)


@cache
def _native():
    """Build the reference decoder once. Validation never calls libzstd."""
    source = Path(__file__).resolve().parents[1] / "p2mr-program-compression/z16.c"
    with TemporaryDirectory(prefix="p2mr-zstd-") as directory:
        library = Path(directory) / "z16.so"
        subprocess.run([*shlex.split(os.environ.get("CC", "cc")), "-std=c11", "-O2",
                        "-shared", "-fPIC", source, "-o", library], check=True)
        lib = C.CDLL(str(library))
    lib.z16_size.argtypes = [C.c_char_p, C.c_size_t, C.POINTER(C.c_size_t)]
    decode_args = [C.POINTER(_Workspace), C.c_char_p, C.c_size_t, C.c_void_p, C.c_size_t]
    lib.z16_decode.argtypes = decode_args
    lib.z16_decode_p2.argtypes = decode_args + [_Page, C.c_void_p]
    lib.z16_plan.argtypes = decode_args + [C.POINTER(C.c_uint16)]
    for function in (lib.z16_size, lib.z16_decode, lib.z16_decode_p2, lib.z16_plan):
        function.restype = C.c_bool
    return lib


def decoded_size(body):
    """Check the CompactSize and schedule prefix. Zero means invalid."""
    size = C.c_size_t()
    return size.value if _native().z16_size(body, len(body), C.byref(size)) else 0


@_Page
def _collect_page(output, offset, page, length):
    C.memmove(output + offset, page, length)


def decode(body, size):
    """After checking the witness expansion limit, decode or return None.

    The reference VM stores all program bytes. The native decoder can
    only use its scheduled slots as match history.
    """
    if not 1 <= size <= LIMIT:
        return None
    out = C.create_string_buffer(size)
    args = (_Workspace(), body, len(body))
    if size <= WHOLE_LIMIT:
        ok = _native().z16_decode(*args, out, size)
    else:
        slots = C.create_string_buffer(WHOLE_LIMIT)
        ok = _native().z16_decode_p2(*args, slots, size, _collect_page, out)
    return out.raw if ok else None


def stock(program, *, min_match=0):
    """Use the entire resident buffer, or a 16 KiB window for P2."""
    from compression.zstd import CompressionParameter, compress

    window_log = 14 if schedule_size(len(program)) else 17
    options = {CompressionParameter.compression_level: 20, CompressionParameter.window_log: window_log}
    if min_match:
        options[CompressionParameter.min_match] = min_match
    return compress(program, options=options)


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


def encode(program, plan=None, *, min_match=0):
    """Generate a candidate, using the relay settings by default."""
    size = len(program)
    if not 1 <= size <= LIMIT:
        return None
    if plan is not None and plan.size != size:
        raise ValueError("wrong program length for page plan")
    body = pack(stock(program, min_match=min_match), size, fifo_schedule(size))
    if body is None:
        return None
    if size > WHOLE_LIMIT:
        # FIFO covers all possible matches. Retain the exact source pages
        # alongside the pages revisited during execution on this input.
        if plan is None:
            plan = PagePlan(size)
        pages = (size + PAGE_BYTES - 1) // PAGE_BYTES
        last_use = (C.c_uint16 * pages)()
        slots = C.create_string_buffer(WHOLE_LIMIT)
        if not _native().z16_plan(_Workspace(), body, len(body), slots, size, last_use):
            return None
        plan.expiry = [max(vm, match) for vm, match in zip(plan.expiry, last_use, strict=True)]
        choices = plan.encode()
        if choices is None:
            return None
        prefix = compact_size(size)
        body = prefix + choices + body[len(prefix) + len(choices):]
    return body if decode(body, size) == program else None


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
