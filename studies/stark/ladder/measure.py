"""Measure the reconstructed 4h stream on one or more decoded programs."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from .parse import build_parser, encode
from .wire import decode


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="+", type=Path)
    args = parser.parse_args()
    rows = []
    with TemporaryDirectory(prefix="regscript-ladder-") as temp:
        executable = build_parser(Path(temp))
        for path in args.program:
            source = path.read_bytes()
            stream = encode(source, executable)
            if decode(stream) != source:
                raise ValueError(f"{path}: encoded stream changed the program")
            rows.append({
                "file": path.name,
                "decoded_bytes": len(source),
                "decoded_sha256": sha256(source).hexdigest(),
                "stream_bytes": len(stream),
                "stream_sha256": sha256(stream).hexdigest(),
            })
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
