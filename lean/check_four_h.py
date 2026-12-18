"""Compare the historical Lean 4HALF byte specification with the Python and native decoders."""
from argparse import ArgumentParser
import ctypes as C
from hashlib import sha256
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

LEAN = Path(__file__).resolve().parent
ROOT = LEAN.parent
sys.path[:0] = [str(ROOT / "demo"), str(ROOT)]
from fips205_spend import make_p2mr_transaction
from inline_repeat import read_compact_size
from studies.stark.ladder import parse, wire

FOUR_H = b"\x04"


DRIVER = '''import RegScript.FourHWire
def main (args : List String) : IO Unit := do
  let dir := System.FilePath.mk args[0]!
  for line in (← IO.FS.readFile (dir / "manifest")).splitOn "\\n" do
    if line.isEmpty then continue
    let [name, budget, valid] := line.splitOn " " | throw (IO.userError line)
    let some physical := budget.toNat? | throw (IO.userError line)
    let item ← IO.FS.readBinFile (dir / name)
    match RegScript.FourHWire.decode item physical with
    | none => unless valid == "reject" do throw (IO.userError ("rejected " ++ name))
    | some out =>
      unless valid == "accept" do throw (IO.userError ("accepted " ++ name))
      unless ByteArray.mk out.toArray == (← IO.FS.readBinFile (dir / (name ++ ".out"))) do
        throw (IO.userError ("output mismatch " ++ name))
'''


def native_decoder(directory):
    so = Path(directory) / "four_h.so"
    subprocess.run([*shlex.split(os.environ.get("CXX", "c++")), "-std=c++17", "-O2",
                    "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
                    ROOT / "studies/stark/ladder/four_h.cpp", "-o", so], check=True)
    lib = C.CDLL(str(so))
    lib.p2mr_4h_size.argtypes = [C.c_void_p, C.c_size_t, C.c_size_t, C.POINTER(C.c_size_t)]
    lib.p2mr_4h_size.restype = C.c_bool
    lib.p2mr_4h_decode.argtypes = [C.c_void_p, C.c_size_t, C.c_size_t, C.c_void_p, C.c_size_t]
    lib.p2mr_4h_decode.restype = C.c_bool
    return lib


def finney_item():
    tx = (ROOT / "studies/finney-ring/finney_4h.tx").read_bytes()
    template = make_p2mr_transaction(b"", leaf_version=0xda, output_scriptpubkey=None)
    witness = tx[len(template.serialize(b"")) - 4:-4]
    count, pos = read_compact_size(witness, 0, len(witness))
    proof_size, pos = read_compact_size(witness, pos, len(witness))
    size, pos = read_compact_size(witness, pos + proof_size, len(witness))
    assert count == 3 and size == 2489 and len(witness) == 46470
    return witness[pos:pos + size], len(witness)


def cases(parser, stwo):
    published = bytes.fromhex("04290080630100000000618cc974e68f18d606630f")
    yield "julian", published, 100, b"\x76\x7e" * 20 + b"\x51"
    yield "empty", FOUR_H + parse.encode(b"", parser), 100, b""
    yield "duplicate", bytes.fromhex("040a0080030100000000419aef2f32f0300583c101"), 100, b"XYYYYXYXYX"
    literal = bytes(range(256))
    yield "all-literals", FOUR_H + wire.encode_tokens(len(literal), literal), 1000, literal
    tokens = [97, 98, 99, (65538, 3), (3, 65540)]
    expected = b"abc" * 21847 + b"bca"
    long_match = FOUR_H + wire.encode_tokens(len(expected), tokens)
    physical = (len(expected) + 15) // 16
    yield "long-match", long_match, physical, expected
    yield "below-ratio", long_match, physical - 1, None
    yield "over-physical-limit", published, 4_000_001, None
    yield "over-decoded-limit", FOUR_H + (4_000_001).to_bytes(3, "little"), 250001, None
    yield "item-over-witness", published, len(published) - 1, None
    yield "trailing", published + b"\0", 100, None
    yield "padding", published[:-1] + b"\x8f", 100, None

    # Explicit meta trees with too many or too few leaves, a first repeat,
    # and a repeat straddling the final alphabet boundary by one entry.
    for name, widths, tail in (
            ("overfull-tree", [1, 1, 1, 0], []),
            ("incomplete-tree", [0, 0, 0, 1], []),
            ("first-repeat", [1, 1, 0, 0], [(0, 1), (0, 2)]),
            ("width-overrun", [0, 0, 1, 1], [(1, 1), (127, 7)] * 3 + [(1, 1), (13, 7)])):
        writer = wire.Writer(0)
        writer.put(0, 4)
        for width in widths:
            writer.put(width, 3)
        for value, width in tail:
            writer.put(value, width)
        yield name, FOUR_H + writer.finish(), 100, None

    for cut in range(len(published)):
        yield f"truncate-{cut}", published[:cut], 100, None
    # A bit flip can encode a different valid program. Compare both verdict and output.
    for bit in range(8 * len(published)):
        changed = bytearray(published)
        changed[bit // 8] ^= 1 << (bit % 8)
        yield f"flip-{bit}", bytes(changed), 100, ...

    for name in ("ring", "wct-fast", "wots-08"):
        record = json.loads((ROOT / f"demo/vectors/deque/{name}.json").read_bytes())
        program = bytes.fromhex(record["program"])
        item = FOUR_H + parse.encode(program, parser)
        yield name, item, len(program) + len(item), program
    item, physical = finney_item()
    expected = wire.decode(item[1:])
    assert sha256(expected).hexdigest() == "8202cf0ed144ec7b5b613919bc6e913d5351fd28219d607933524af28d391ce0"
    yield "finney", item, physical, expected
    if stwo:
        program = (stwo / "program.bin").read_bytes()
        item = FOUR_H + (stwo / "program.4h").read_bytes()
        assert len(item) == 5867 and sha256(program).hexdigest() == "b360aa152d99f1ca9f7a6a56bdee2211d7315180f35c7b31a3a5df31c77704b6"
        yield "stwo", item, 230774, program


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--stwo", type=Path, help="include the local batched Stwo program and 4HALF fixture")
    args = cli.parse_args()
    with TemporaryDirectory(prefix="regscript-lean-4h-") as tmp:
        directory = Path(tmp)
        parser = parse.build_parser(tmp)
        lib = native_decoder(tmp)
        manifest = []
        for name, item, physical, expected in cases(parser, args.stwo):
            try:
                output = None
                if item.startswith(FOUR_H) and len(item) <= physical <= wire.MAX_OUTPUT:
                    size = int.from_bytes(item[1:4], "little") & 0x3fffff
                    if size <= 16 * physical:
                        output = wire.decode(item[1:])
            except wire.Reject:
                output = None
            if expected is not ... and output != expected:
                raise ValueError(f"reference disagrees with {name}")
            declared = C.c_size_t()
            admissible = lib.p2mr_4h_size(item, len(item), physical, C.byref(declared))
            buffer = C.create_string_buffer(declared.value)
            valid = lib.p2mr_4h_decode(item, len(item), physical, buffer, declared.value)
            if valid != (output is not None) or (valid and (not admissible or buffer.raw != output)):
                raise ValueError(f"native disagrees with {name}")
            (directory / name).write_bytes(item)
            if output is not None:
                assert size == len(output)
                (directory / (name + ".out")).write_bytes(output)
            manifest.append(f"{name} {physical} {'accept' if valid else 'reject'}")
        (directory / "manifest").write_text("\n".join(manifest))
        driver = directory / "Compare.lean"
        driver.write_text(DRIVER)
        subprocess.run(["lake", "env", "lean", "--run", str(driver), tmp], cwd=LEAN, check=True)
        print(f"4HALF: Lean, Python and C++ agree on acceptance and output for {len(manifest)} presentations.")


if __name__ == "__main__":
    main()
