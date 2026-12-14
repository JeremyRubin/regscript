"""Compare generic encodings of one opaque program, checking every round trip.

Sizes include the decoded length, either in the frame or as four little-endian
bytes preceding a raw stream. They exclude any study-specific codec selector.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import zlib


def compare(path, extra):
    program = path.read_bytes()
    length = len(program).to_bytes(4, "little")
    rows = []

    def record(codec, level, window, encoded, decoded, **parameters):
        if decoded != program:
            raise ValueError(f"{codec} did not reproduce the input")
        rows.append(dict(codec=codec, level=level, window_limit=window,
                         encoding_bytes=len(encoded), **parameters))

    def cli(*args, data=None):
        return subprocess.check_output(args, input=data)

    versions = {"zlib": zlib.ZLIB_RUNTIME_VERSION,
                "lz4": cli("lz4", "--version").decode().strip(),
                "zstd": cli("zstd", "--version").decode().strip()}
    for log in range(12, 16):
        compress = zlib.compressobj(9, zlib.DEFLATED, -log)
        item = length + compress.compress(program) + compress.flush()
        record("raw DEFLATE", 9, 1 << log, item, zlib.decompress(item[4:], -log),
               encoder="zlib")

    # Both LZ4 frame modes use 64 KiB blocks and the same level and encoder.
    for level in (1, 12):
        for mode in ("-BI", "-BD"):
            frame = cli("lz4", "-qc", f"-{level}", "-B4", mode, "-T1",
                        "--no-frame-crc", "--content-size", str(path))
            record("LZ4", level, 65_535, frame, cli("lz4", "-dqc", data=frame),
                   block_bytes=65_536, linked=(mode == "-BD"))

    for log in range(14, 21):
        for level in (3, 12, 19):
            frame = cli("zstd", "-qc", "--single-thread", "--no-check", f"-{level}",
                        f"--zstd=wlog={log}", str(path))
            decoded = cli("zstd", "-dqc", f"-M{1 << log}", data=frame)
            record("Zstandard", level, 1 << log, frame, decoded)

    if extra:
        versions["libdeflate"] = cli("libdeflate-gzip", "-V").decode().splitlines()[0]
        gzip = cli("libdeflate-gzip", "-12", "-c", data=program)
        # Stdin gives a fixed gzip header with no optional fields.
        if gzip[:4] != b"\x1f\x8b\x08\x00":
            raise ValueError("unexpected gzip header")
        item = length + gzip[10:-8]
        record("raw DEFLATE", 12, 32_768, item, zlib.decompress(item[4:], -15),
               encoder="libdeflate")

        versions["xz"] = cli("xz", "--version").decode().strip()
        for log in (12, 13, 14, 15, 16):
            args = ("xz", "--format=raw", f"--lzma1=preset=9,dict={1 << log},lc=0,lp=0,pb=0")
            item = length + cli(*args, "-c", data=program)
            record("LZMA1", 9, 1 << log, item, cli(*args, "-dc", data=item[4:]),
                   lc=0, lp=0, pb=0)

        versions["brotli"] = cli("brotli", "--version").decode().strip()
        for log in (14, 15, 16, 20):
            item = length + cli("brotli", "-q", "11", "-w", str(log), "-c", str(path))
            record("Brotli", 11, (1 << log) - 16, item, cli("brotli", "-dc", data=item[4:]))

    return {"decoded_bytes": len(program), "program_sha256": sha256(program).hexdigest(),
            "versions": versions, "encodings": rows}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path, help="decoded program.bin from wide_replay.py")
    parser.add_argument("--extra", action="store_true", help="also measure libdeflate-gzip, xz and brotli")
    args = parser.parse_args()
    print(json.dumps(compare(args.program.resolve(), args.extra), indent=2))
