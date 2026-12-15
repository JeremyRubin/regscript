"""Measure ForHALF streams on decoded programs and verify each round trip."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from .parse import build_parser, encode
from .wire import decode


REFERENCE_SHA256 = "cb6e2ec6f1995def2c4d95f42284f8b23986265d290148e84e302fdeb9ce981d"


def load_reference(path):
    """Load the exact reference decoder published with Moik's 4H specification."""
    source = path.read_bytes()
    if sha256(source).hexdigest() != REFERENCE_SHA256:
        raise ValueError(f"{path}: expected published s4h_header.py, SHA-256 {REFERENCE_SHA256}")
    namespace = {}
    exec(compile(source, str(path), "exec"), namespace)
    return namespace["decode"]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="+", type=Path)
    parser.add_argument("--reference-decoder", type=Path,
                        help="cross-check against the pinned s4h_header.py")
    args = parser.parse_args()
    reference = load_reference(args.reference_decoder) if args.reference_decoder else None
    rows = []
    with TemporaryDirectory(prefix="regscript-ladder-") as temp:
        executable = build_parser(Path(temp))
        for path in args.program:
            source = path.read_bytes()
            stream = encode(source, executable)
            if decode(stream) != source:
                raise ValueError(f"{path}: encoded stream changed the program")
            row = {
                "file": path.name,
                "decoded_bytes": len(source),
                "decoded_sha256": sha256(source).hexdigest(),
                "stream_bytes": len(stream),
                "stream_sha256": sha256(stream).hexdigest(),
            }
            if reference:
                if reference(stream) != source:
                    raise ValueError(f"{path}: published reference decoder disagrees")
                row["reference_decoder_sha256"] = REFERENCE_SHA256
            rows.append(row)
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
