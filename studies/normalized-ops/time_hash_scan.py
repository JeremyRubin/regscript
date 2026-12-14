"""Time warm forward scans on resident decoded programs, checking both results."""

from argparse import ArgumentParser
import ctypes as C
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory

from bench import Span, build_host, timer
from fixture import finney_fixture, fips_fixture, stwo_fixture
from hash_corpus import reservation


def measure(host, library, fixture):
    program = Span.of(fixture.program)
    ops, hashes = reservation(library, fixture.program)
    repeats = max(8, min(16384, 4000000 // program.len))
    plain = lambda: host.study_scan_batch(library.study_normalized, program, ops, repeats)
    weighted = lambda: host.study_hash_scan_batch(library.study_hash_work, program, ops, hashes, repeats)
    assert plain() and weighted()
    plain_samples, weighted_samples = [], []
    order = [(plain, plain_samples), (weighted, weighted_samples)]
    for _ in range(12):
        for scan, samples in order:
            wall_ms, _ = timer(scan)
            samples.append(1000 * wall_ms / repeats)
        order.reverse()
    print(f"{fixture.name:20} {median(plain_samples):10.3f} {median(weighted_samples):11.3f}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path)
    parser.add_argument("--stwo-batch", type=Path)
    parser.add_argument("--finney-file", type=Path)
    args = parser.parse_args()
    library = C.CDLL(str(args.library.resolve()))
    fixtures = [fips_fixture()]
    if args.finney_file:
        fixtures.append(finney_fixture(args.finney_file))
    if args.stwo_batch:
        fixtures.append(stwo_fixture(args.stwo_batch))
    with TemporaryDirectory() as directory:
        host = build_host(Path(directory))
        host.study_hash_scan_batch.argtypes = [C.c_void_p, Span, C.c_uint32, C.c_uint32, C.c_uint]
        host.study_hash_scan_batch.restype = C.c_bool
        print("                       ops (µs)   both (µs)")
        for fixture in fixtures:
            measure(host, library, fixture)
