"""Benchmark the fixed-workspace decoder on pinned Stwo and optional site examples."""
from argparse import ArgumentParser
from compression.zstd import decompress
import csv
from dataclasses import replace
from hashlib import sha256
import os
from pathlib import Path
import shlex
from statistics import median
from subprocess import check_call, check_output
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
STARK = HERE.parent
sys.path[:0] = [str(STARK), str(STARK.parents[1] / "demo")]
from check_codec_pages import PROGRAMS, peak
from deque_compiler import compile_program
from deque_replay import spend
from ladder import parse, wire
from page_schedule import PagePlan, PageSchedule, schedule_size
from register_vm import BLOCK_COMPUTE_LIMIT, execute_register, reserve_transaction
from replay import upstream_fixture
from script_vm import witness_size
from compact_zstd import encode, pack, restore, stock


def profile_name(size):
    # The default level 20 window already covers a resident program.
    return "Zstd-20-16KiB" if schedule_size(size) else "Zstd-20"


def build(out, educational):
    cc = shlex.split(os.environ.get("CC", "cc"))
    cxx = shlex.split(os.environ.get("CXX", "c++"))
    codecs = STARK.parents[1] / "p2mr-program-compression"
    cflags = shlex.split(check_output(["pkg-config", "--cflags", "libzstd"], text=True))
    libdir = check_output(["pkg-config", "--variable=libdir", "libzstd"], text=True).strip()
    check_call([*cc, "-std=c11", "-O2", "-c", codecs / "z16.c", "-o", out / "z16.o"])
    extra = []
    if educational:
        # Keep libzstd's public names separate from the educational copy.
        check_call([*cc, "-O2", "-std=c11", "-DZDEC_NO_DICTIONARY",
                    "-DZSTD_decompress=edu_decompress",
                    "-DZSTD_decompress_with_dict=edu_decompress_with_dict",
                    "-DZSTD_get_decompressed_size=edu_get_decompressed_size",
                    "-c", educational / "zstd_decompress.c", "-o", out / "edu.o"])
        extra = ["-DWITH_EDUCATIONAL", out / "edu.o"]
    check_call([*cxx, "-std=c++17", "-O2", *cflags, "-I", codecs, "-I", STARK / "ladder",
                *extra, HERE / "bench.cpp", STARK / "ladder/four_h.cpp", out / "z16.o",
                Path(libdir) / "libzstd.a", "-o", out / "bench"])


def fixture(out, name, program, parser):
    four = parse.encode(program, parser)
    frame = stock(program)
    (out / f"{name}.bin").write_bytes(program)
    (out / f"{name}.4h").write_bytes(b"\x04" + four)
    (out / f"{name}.zst").write_bytes(frame)
    return four, frame


def compact_item(out, name, program, frame, tape=b"", plan=None):
    body = encode(program, plan)
    if body != pack(frame, len(program), tape):
        raise ValueError(f"{name} reference encoding differs from the measured blocks or schedule")
    if body is None:
        return None
    rebuilt = restore(body)
    if rebuilt != frame or decompress(rebuilt) != program:
        raise ValueError(f"{name} failed stock reconstruction")
    (out / f"{name}.z16").write_bytes(body)
    return 1 + len(body)  # Include the P2MR selector.


def stwo(upstream, out, parser, sizes):
    profile, chunks, _ = upstream_fixture(upstream)
    proof = b"".join(chunks)
    with (STARK / "packed-codecs.csv").open(newline="") as f:
        rows = {(r["layout"], r["codec"]): r for r in csv.DictReader(f)}
    for layout, digest in PROGRAMS.items():
        program, _, _ = compile_program(profile, batched=layout == "batch")
        if sha256(program).hexdigest() != digest:
            raise ValueError(f"{layout} program differs from the pinned benchmark")
        four, frame = fixture(out, layout, program, parser)
        row = rows[layout, profile_name(len(program))]
        if (sha256(frame).hexdigest() != row["stream_sha256"] or
                sha256(four).hexdigest() != rows[layout, "4HALF"]["stream_sha256"]):
            raise ValueError(f"{layout} stream mismatch, check the encoder versions")

        # Give the encoder just the VM reads. Compare its schedule with
        # the one obtained by adding the pinned match history separately.
        tx = spend(program)
        plan = PagePlan(len(program))
        raw = execute_register(program, [proof], tx.control_block, sighash_context=tx.context, plan=plan)
        history = bytes.fromhex(row["history_last_hex"])
        combined = PagePlan(len(program))
        combined.expiry = [max(e, h) for e, h in zip(plan.expiry, history, strict=True)]
        tape = combined.encode()
        if tape is None or peak(combined.expiry) != int(row["combined_pages"]):
            raise ValueError(f"{layout} schedule mismatch")
        item = compact_item(out, layout, program, frame, tape, plan)
        if item is None:
            raise ValueError(f"{layout} has no compact encoding")
        physical = witness_size([proof, bytes(item), tx.control_block])
        if len(program) > 16 * physical:
            raise ValueError(f"{layout} exceeds expansion limit")
        _, ticks = reserve_transaction([(physical, program)], BLOCK_COMPUTE_LIMIT)
        paid = execute_register(program, [proof], tx.control_block, sighash_context=tx.context,
                                compute_ticks=ticks, physical_program_bytes=item,
                                schedule=PageSchedule(len(program), tape) if tape else None)
        if paid != replace(raw, budget_remaining=ticks - raw.budget_spent):
            raise ValueError(f"{layout} execution changed")
        baseline = rows[layout, "4HALF"]
        sizes.append(("Stwo", layout, "verifier", len(program), baseline["item_bytes"],
                      row["item_bytes"], item, witness_size([proof, program, tx.control_block]),
                      baseline["witness_bytes"], row["witness_bytes"], physical))

    # Project the same depth-zero framing for the original GSR proof items.
    # Only match reads are known for this script, so exclude it from VM timings.
    program = bytes.fromhex(profile["script"])
    four = parse.encode(program, parser)
    plan = PagePlan(len(program))
    if wire.decode(four, check_match=plan.check_match) != program or plan.encode() is None:
        raise ValueError("GSR 4HALF history does not fit")
    body = encode(program)
    frame = stock(program)
    if body is None or restore(body) != frame:
        raise ValueError("GSR compact Zstd projection failed")
    overhead = 5 + schedule_size(len(program))  # Earlier P2 wrapper.
    items = (len(four) + overhead, len(frame) + overhead, len(body) + 1)
    physical = [witness_size([*chunks, bytes(n), b"\xc1"]) for n in (len(program), *items)]
    if len(program) > 16 * min(physical):
        raise ValueError("GSR projection exceeds expansion limit")
    sizes.append(("Stwo", "gsr", "projection", len(program), *items, *physical))


def catalog(wasm, out, parser, language, sizes):
    from playground_codecs import samples

    distinct, paired = {}, set()
    with (STARK / f"{language}-codecs.csv").open(newline="") as f:
        cases = samples(wasm, gsr=language == "gsr")
        for case, row in zip(cases, csv.DictReader(f), strict=True):
            if case.program not in distinct:
                key = language + "-" + case.name.replace("/", "-")
                four, frame = fixture(out, key, case.program, parser)
                item = compact_item(out, key, case.program, frame)
                distinct[case.program] = key, len(four) + 1, len(frame) + 1, item
            key, four_size, zstd_size, item = distinct[case.program]
            expected = (row["example"], int(row["program_bytes"]), int(row["witness_bytes"]),
                        int(row["4HALF"]), int(row[profile_name(len(case.program))]))
            if (case.name, len(case.program), case.witness, four_size, zstd_size) != expected:
                raise ValueError(f"{case.name} differs from the measured catalog")
            four_witness = case.witness - case.savings(four_size)[1]
            framed = case.witness - case.savings(zstd_size)[1]
            compact = case.witness - case.savings(item)[1] if item else case.witness
            sizes.append((language, case.name, case.kind, len(case.program), four_size,
                          zstd_size, item, case.witness, four_witness, framed, compact))
            if compact < case.witness and four_witness < case.witness:
                paired.add(key)
    return [key for key, _, _, item in distinct.values() if item], paired


def run(args, out):
    build(out, args.educational)
    parser = parse.build_parser(out)
    sizes = []
    stwo(args.upstream, out, parser, sizes)
    names = list(PROGRAMS)
    pairs = {}
    if args.wasm:
        for language in ("playground", "gsr"):
            keys, pairs[language] = catalog(args.wasm, out, parser, language, sizes)
            names.extend(keys)
    results = check_output([out / "bench", out, *names], text=True)
    if args.sizes:
        with args.sizes.open("w", newline="") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(["corpus", "example", "kind", "program_bytes", "4half_item",
                             "framed_item", "compact_item", "raw_witness", "4half_witness",
                             "framed_witness", "compact_witness"])
            writer.writerows(sizes)
    sys.stdout.write(results)
    times = {(r["layout"], r["decoder"]): float(r["median_us"])
             for r in csv.DictReader(results.splitlines())}
    for language, keys in pairs.items():
        print(f"{language}, {len(keys)} distinct programs where both encodings save bytes",
              file=sys.stderr)
        for other in ("4HALF", "libzstd-static"):
            ratios = [times[k, "z16"] / times[k, other] for k in keys]
            print(f"  median z16 / {other} = {median(ratios):.3f}", file=sys.stderr)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("upstream", type=Path, help="pinned GSR Stwo checkout")
    cli.add_argument("--educational", type=Path, help="v1.5.7 doc/educational_decoder directory")
    cli.add_argument("--wasm", type=Path, help="also compare the built site's wasm examples")
    cli.add_argument("--sizes", type=Path, help="save projected item and witness byte counts")
    with TemporaryDirectory() as tmp:
        run(cli.parse_args(), Path(tmp))
