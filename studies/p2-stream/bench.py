"""Compare resident expansion plus execution to the experimental P2 verifier.

These are warm wall times including the C decoder and any worker startup.
Both hosts compare bytes against the fixture in place of transaction crypto.
"""

import argparse
import ctypes as C
import os
from pathlib import Path
import shlex
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from check import Authorize, ROOT, padding, verifier
from compact_zstd import LIMIT, WHOLE_LIMIT, _Page, _Workspace
from conformance import (Digest, HostServices, Result, Schnorr, Span, StatusAuthenticate,
                         StatusDomain, StatusSighash, Verifier)
from p2mr_transport import encode_program
from page_schedule import PAGE_BYTES, SLOTS
from register_deque import deque_program
from register_encoding import branch
from register_vm import TICKS_PER_CU, input_allowance
from script_vm import witness_size


# Avoid crossing into Python (and acquiring the GIL) on every decoder page.
HOST = """
#include "register_script.h"
#include <assert.h>
#include <string.h>

void collect(void *out, size_t offset, const uint8_t *page, size_t n) {
    memcpy((uint8_t *)out + offset, page, n);
}
void compare_page(void *expected, size_t offset, const uint8_t *page, size_t n) {
    assert(!memcmp((uint8_t *)expected + offset, page, n));
}
RsStatus compare_all(void *expected, RsSpan program, RsSpan control, RsSpan annex) {
    return memcmp(expected, program.data, program.len) ? RS_INVALID : RS_VALID;
}
"""


def callbacks():
    with TemporaryDirectory(prefix="p2-bench-") as directory:
        library = Path(directory) / "host.so"
        subprocess.run([*shlex.split(os.environ.get("CC", "cc")), "-O2", "-std=c11", "-shared",
                        "-fPIC", "-I", ROOT / "interpreter", "-x", "c", "-", "-o", library],
                       input=HOST, text=True, check=True)
        return C.CDLL(str(library))


def decoder(library):
    lib = C.CDLL(str(library.resolve()))
    lib.z16_decode_p2.argtypes = [C.POINTER(_Workspace), C.c_char_p, C.c_size_t,
                                  C.c_void_p, C.c_size_t, _Page, C.c_void_p]
    lib.z16_decode_p2.restype = C.c_bool
    lib.p2_open.argtypes = [C.c_char_p, C.c_size_t, C.c_size_t, _Page, C.c_void_p]
    lib.p2_open.restype = C.c_void_p
    lib.p2_finish.argtypes = [C.c_void_p]
    lib.p2_finish.restype = C.c_bool
    return lib


def benchmark(stream, resident, name, program, host, lib, repeats):
    item = encode_program(program)
    body = item[1:]
    expected = Span.of(program)
    v = Verifier(user=expected.data)
    # These fixtures use constants and branches only. Fail on any crypto request.
    services = HostServices(user=expected.data, authenticate=StatusAuthenticate(("compare_all", host)),
                            sighash=StatusSighash(lambda *_: 2), domain=StatusDomain(lambda *_: 2),
                            digest=Digest(lambda *_: False), schnorr=Schnorr(lambda *_: False))
    page = _Page(("compare_page", host))
    authorize = Authorize(lambda _, size, control, annex: size == len(program))
    decode = lib.z16_decode_p2
    no_page = _Page()
    collect = _Page(("collect", host))
    work = _Workspace()
    slots = C.create_string_buffer(WHOLE_LIMIT)
    expanded = C.create_string_buffer(len(program))
    items = [b"", item, b"\xdb"]
    wire = (Span * 3)(*map(Span.of, items))
    decoded = Span(C.addressof(expanded), len(program))
    result = Result()
    ticks = C.c_uint32()
    budget = TICKS_PER_CU * input_allowance(witness_size(items), program)

    def flat():
        return (decode(work, body, len(body), slots, len(program), collect, expanded)
                and resident(services, wire, 3, decoded, result))

    # Both baselines visit each page only on the first pass, like the VM.
    def raw():
        return (decode(work, body, len(body), slots, len(program), page, expected.data)
                and decode(work, body, len(body), slots, len(program), no_page, None))

    def drain():
        for visit in (page, no_page):
            cursor = lib.p2_open(body, len(body), len(program), visit, expected.data)
            if not cursor or not lib.p2_finish(cursor):
                return False
        return True

    def scheduled():
        ticks.value = budget
        return stream(v, wire, 3, ticks, result, page, authorize)

    runs = (flat, raw, drain, scheduled)
    times = {run: [] for run in runs}
    for i in range(repeats + 1):
        for run in (runs if i % 2 == 0 else reversed(runs)):
            start = perf_counter_ns()
            ok = run()
            elapsed = perf_counter_ns() - start
            assert ok, run.__name__
            if i:
                times[run].append(elapsed)
            elif run == flat:
                receipt = result.report()
            if run in (flat, scheduled):
                assert result.report() == receipt
    base, direct, drained, streamed = (median(samples) / 1e3 for samples in times.values())
    print(f"{name:<9} {len(program):>8} {len(item):>8} {base:>10.1f} {direct:>10.1f}"
          f" {drained:>10.1f} {streamed:>10.1f} {streamed / base:>7.2f}x")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stream", type=Path)
    parser.add_argument("resident", type=Path)
    parser.add_argument("--repeats", type=int, default=21)
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    host = callbacks()
    lib = decoder(args.stream)
    with verifier(args.stream) as stream, verifier(args.resident, resident=True) as resident:
        print(f"Median of {args.repeats} runs in microseconds, comparing fixture bytes without crypto")
        print("Two passes without VM reads compare direct decoding and worker drains.")
        print("case       decoded     item   resident  2x decode   2x drain     stream   vs res")
        # Directory bytes put the smallest case just over the P2 threshold.
        for pages in (SLOTS, 2 * SLOTS, (LIMIT - 9) // PAGE_BYTES):
            code = padding(pages)
            benchmark(stream, resident, "linear", deque_program([], code), host, lib, args.repeats)
            skipped = deque_program([], branch(0x10, code))
            benchmark(stream, resident, "skipped", skipped, host, lib, args.repeats)
