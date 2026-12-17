"""Print the public Level I KAT-0 key or sign a 32-byte test digest."""

import argparse
from pathlib import Path
import subprocess
import sys

from rv_image import GUEST, check_revision


def kat_key(source):
    check_revision(source)
    kat = source / "KAT/PQCsignKAT_270_SQIsign_p324_3.rsp"
    with kat.open() as f:
        for line in f:
            if line.strip() == "count = 0":
                break
        record = dict(line.rstrip().split(" = ") for line in iter(f.readline, "\n"))
    return bytes.fromhex(record["pk"]), bytes.fromhex(record["sk"])


def sign(source, build, digest):
    key, secret = kat_key(source)
    if len(digest) != 32:
        raise ValueError("expected a 32-byte transaction digest")
    subprocess.run(["cmake", "-S", GUEST / "signer", "-B", build,
                    f"-DSQISIGN_SOURCE={source.resolve()}", "-DCMAKE_BUILD_TYPE=Release"],
                   stdout=sys.stderr, check=True)
    subprocess.run(["cmake", "--build", build, "--target", "fixture_signer", "--parallel", "2"],
                   stdout=sys.stderr, check=True)
    return subprocess.check_output([build / "fixture_signer"], input=secret + key + digest)


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("source", type=Path)
    args.add_argument("digest", nargs="?", type=bytes.fromhex)
    args.add_argument("--build", type=Path, default=Path("build/sqisign-fixture-signer"))
    opt = args.parse_args()
    if opt.digest is None:
        print(kat_key(opt.source)[0].hex())
    else:
        print(sign(opt.source, opt.build, opt.digest).hex())
