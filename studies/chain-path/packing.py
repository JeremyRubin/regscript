"""Round-trip the two published transport candidates for these small programs."""

import ctypes as C
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "interpreter"), str(ROOT / "studies/stark")]

from conformance import Span
from compression_tradeoff import Encoder
from ladder.parse import build_parser, encode
from ladder.wire import decode
from lookback.frame_reader import decode_block_into


class Encoders:
    def __init__(self, directory):
        self.parser = build_parser(directory)
        library = directory / "frame.so"
        subprocess.run(["cc", "-O2", "-std=c11", "-fPIC", "-shared", "-I", ROOT / "interpreter",
                        ROOT / "studies/stark/lookback/lz4.c", "-o", library], check=True)
        self.frame = C.CDLL(str(library)).rs_lookback_frame
        self.frame.argtypes = [C.POINTER(Encoder), Span, C.c_void_p, C.c_size_t]
        self.frame.restype = C.c_size_t

    def sizes(self, program):
        stream = encode(program, self.parser)
        assert decode(stream) == program
        framed = bytearray(b"\x01" + len(program).to_bytes(4, "little") + b"\x0e")
        for offset in range(0, len(program), 16384):
            chunk = program[offset:offset + 16384]
            out = C.create_string_buffer(len(chunk) + 4)
            used = self.frame(C.byref(Encoder()), Span.of(chunk), out, len(out))
            assert used >= 4
            record = out.raw[:used]
            header = int.from_bytes(record[:4], "little")
            assert header & 0x7fffffff == used - 4
            if header >> 31:
                assert record[4:] == chunk
            else:
                restored = bytearray(len(chunk))
                decode_block_into(record[4:], restored, lambda _: None)
                assert restored == chunk
            framed.extend(record)
        return dict(raw=len(program), framed_lz4=len(framed), four_h=1 + len(stream))
