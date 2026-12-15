"""Measure native ForHALF decoding into a reused buffer, checking pinned output bytes."""

from argparse import ArgumentParser
from ctypes import CDLL, c_bool, c_size_t, c_void_p, create_string_buffer
from hashlib import sha256
import json
import os
from pathlib import Path
import shlex
from statistics import median
from subprocess import check_call
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from .wire import decode, encode_tokens


def checked_fixture(native, packed, expected):
    assert decode(packed) == expected
    # Keep both ctypes buffers alive across all timed calls.
    source = create_string_buffer(b"\x04" + packed)
    destination = create_string_buffer(max(1, len(expected)))

    def run():
        return native(source, len(packed) + 1, 4_000_000, destination, len(expected))

    assert run() and destination.raw[:len(expected)] == expected
    return run


def verify_native(native):
    published = bytes.fromhex("290080630100000000618cc974e68f18d606630f")
    checked_fixture(native, published, bytes.fromhex("767e") * 20 + b"\x51")
    duplicate = bytes.fromhex("0a0080030100000000419aef2f32f0300583c101")
    checked_fixture(native, duplicate, b"XYYYYXYXYX")
    for data in (b"", b"x", bytes(range(256))):
        checked_fixture(native, encode_tokens(len(data), data), data)
    tokens = list(b"abcd") + [(3, 4), (7, 3), (9, 2), (11, 4), (67, 2), (258, 1),
                              (259, 1), (514, 2), (515, 3), (65538, 4), (227, 32769)]
    packed = encode_tokens(sum(1 if isinstance(t, int) else t[0] for t in tokens), tokens)
    checked_fixture(native, packed, decode(packed))
    dest = create_string_buffer(41)
    for invalid in (published[:2], published[:-1], published + b"\0",
                    published[:-1] + b"\x8f\0", bytes(8)):
        assert not native(b"\x04" + invalid, len(invalid) + 1, 4_000_000, dest, 41)


def benchmark(fixtures, native, batches, iterations):
    cases = []
    for packed_path, raw_path in fixtures:
        packed, raw = Path(packed_path).read_bytes(), Path(raw_path).read_bytes()
        run = checked_fixture(native, packed, raw)
        row = dict(bytes=len(packed), raw_bytes=len(raw), sha256=sha256(packed).hexdigest(),
                   batch_us=[])
        cases.append((run, row))
    for run, _ in cases:
        for _ in range(8):
            assert run()
    for batch in range(batches):
        order = cases[batch % len(cases):] + cases[:batch % len(cases)]
        for run, row in order:
            start = perf_counter_ns()
            for _ in range(iterations):
                assert run()
            row["batch_us"].append((perf_counter_ns() - start) / (1000 * iterations))
    for _, row in cases:
        row["median_us"] = median(row["batch_us"])
    return [row for _, row in cases]


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--fixture", action="append", nargs=2, metavar=("PACKED", "DECODED"))
    ap.add_argument("--batches", type=int, default=16)
    ap.add_argument("--iterations", type=int, default=128)
    args = ap.parse_args()
    if not __debug__ or min(args.iterations, args.batches) <= 0:
        ap.error("use positive iteration counts and run with assertions enabled")
    with TemporaryDirectory() as tmp:
        so = str(Path(tmp) / "decode_4h.so")
        check_call([*shlex.split(os.environ.get("CXX", "c++")), "-std=c++17", "-O2", "-shared",
                    "-fPIC", str(Path(__file__).resolve().parents[3] / "p2mr-program-compression/four_h.cpp"), "-o", so])
        lib = CDLL(so)
        native = lib.p2mr_4h_decode
        native.argtypes = [c_void_p, c_size_t, c_size_t, c_void_p, c_size_t]
        native.restype = c_bool
        verify_native(native)
        if args.fixture:
            print(json.dumps(benchmark(args.fixture, native, args.batches, args.iterations), indent=2))
