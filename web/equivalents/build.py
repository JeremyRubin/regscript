"""Build editable source listings from the same catalog and bytecode as the VM."""

import json
from pathlib import Path
import subprocess
import sys
from functools import partial
from hashlib import sha256

from translate import translate

WEB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(WEB.parent / "demo"))


from tempfile import TemporaryDirectory
from benchmarks import stwo_benchmarks
from p2mr_transport import encode_program
from studies.stark.ladder.parse import build_parser
from sizes import measure


def scan(fixture):
    program = fixture["programHex"][4:]
    state = fixture["expectedState"]
    if state == "reserved":
        script, code = "OP_SUCCESS79", "()"
    elif program == "b00001f0b01320":
        script, code = "0xf0 OP_DROP OP_0 OP_VERIFY", "let literal: u8 = 0xf0;\n    assert!(false);"
    elif program == "b01e80b01320":
        script, code = "OP_NOP OP_0 OP_VERIFY", "assert!(false);"
    elif state == "rejected":
        script, code = "OP_RETURN", "panic!()"
    elif program == "b0251113c0ff0102":
        script = "0x01 0x03 OP_XOR 0x02 OP_EQUAL"
        code = "assert!(jet::eq_8(jet::xor_8(0x01, 0x03), 0x02));"
    elif program == "b00002b00f":
        script, code = "0xb00f OP_DROP OP_TRUE", "let literal: u16 = 0xb00f;"
    else:
        raise ValueError("Missing translation of executed scan vector " + program)
    note = f"{fixture['label']}\nRegScript bytes: {program}\n{fixture['description']}"
    return dict(
        gsr="".join("# " + line + "\n" for line in note.splitlines()) + "\n" + script + "\n",
        simplicity="".join("// " + line + "\n" for line in note.splitlines())
        + f"\nfn main() {{\n    {code}\n}}\n",
    )


def delegation(fixture):
    # The original source is a depth-zero, single-leaf P2MR. Spending that
    # output already requires the host to verify its tapscript signature.
    source, delegate = fixture["witnesses"]
    sig, script, control = source
    payload, path = delegate
    assert control == "c1" and payload == "00" and path.startswith("eb") and len(path) == 66
    assert len(sig) == 128 and script.startswith("20") and script.endswith("ac")
    tag = sha256(b"TapLeaf").digest()
    leaf = sha256(tag * 2 + bytes([0xC0, 34]) + bytes.fromhex(script)).digest()
    assert leaf.hex() == path[2:]
    spent = bytes.fromhex("5220") + leaf
    assert fixture["spentOutputs"][0][18:] == spent.hex()
    return dict(
        gsr=f"""# Sibling delegation · signed two-input spend
0x000001000000 OP_TX OP_0 OP_NUMEQUAL OP_IF
    # Input 0 authorizes the transaction with the source key.
    0x{script[2:-2]} OP_CHECKSIG
OP_ELSE
    # Input 1 requests its sibling, the original funded depth-zero source leaf.
    0x000001000000 OP_TX OP_1 OP_NUMEQUALVERIFY
    0x000002000000 OP_TX OP_0 OP_EQUALVERIFY      # no delegate annex
    OP_0 0x000000300800 OP_TX                    # input 0's spent scriptPubKey
    0x{spent.hex()} OP_EQUAL
OP_ENDIF
""",
        simplicity=f"""// Sibling delegation · signed two-input spend
fn check_delegate() {{
    assert!(jet::eq_32(jet::current_index(), 1));
    assert!(is_none::<u256>(jet::current_annex_hash()));
    // The sibling in the delegate's path is the funded depth-zero source root.
    let ctx: Ctx8 = jet::sha_256_ctx_8_add_2(jet::sha_256_ctx_8_init(), 0x5220);
    let ctx: Ctx8 = jet::sha_256_ctx_8_add_32(ctx, 0x{leaf.hex()});
    let source_script_hash: u256 = jet::sha_256_ctx_8_finalize(ctx);
    assert!(jet::eq_256(unwrap(jet::input_script_hash(0)), source_script_hash));
}}

fn main() {{
    match jet::eq_32(jet::current_index(), 0) {{
        true => jet::bip_0340_verify((0x{script[2:-2]}, jet::sig_all_hash()), witness::SOURCE_SIGNATURE),
        false => check_delegate(),
    }};
}}
""",
    )


def build(site, parser):
    directory = site / "wasm"
    out = site / "equivalents"
    out.mkdir(exist_ok=True)
    catalog = json.loads((directory / "examples.json").read_text())
    encode = partial(encode_program, parser=parser)
    # Use the editor's canonical decoder. A decode error on an ordinary leaf
    # fails the build rather than publishing an unrelated comparison.
    asm = json.loads(subprocess.check_output(["node", WEB / "equivalents/disassemble.mjs", directory]))
    for entry in catalog:
        id_ = entry["id"]
        fixture = json.loads((directory / f"{id_}.json").read_text())
        layout = {}
        if entry.get("regscriptOnly"):
            source = {}
        elif entry["kind"] == "scan":
            source = scan(fixture)
        elif entry["kind"] == "transaction":
            assert id_ == "delegation"
            source = delegation(fixture)
        else:
            source = translate(asm[id_]["statements"], fixture, entry, layout)
        for lang, ext in (("gsr", "gsr"), ("simplicity", "simf")):
            if lang in source:
                (out / f"{id_}.{ext}").write_text(source[lang])

        program = bytes.fromhex(asm[id_]["hex"] if id_ in asm else fixture.get("programHex", ""))
        entry["sizes"] = measure(entry, fixture, source, layout, program, out / f"{id_}.simf", encode)
    (directory / "examples.json").write_text(json.dumps(catalog, indent=2) + "\n")
    benchmarks = list(stwo_benchmarks(WEB.parent / "studies"))
    (out / "benchmarks.json").write_text(json.dumps(benchmarks, indent=2) + "\n")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        build(Path(sys.argv[1]), build_parser(tmp))
