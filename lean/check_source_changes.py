"""Distinguish a changed generated C file from a change to the program Lean runs."""

from collections import Counter
import json
import os
from pathlib import Path
import re
from runpy import run_path
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory

LEAN = Path(__file__).resolve().parent
ROOT = LEAN.parent


def check_alu_tables(tree):
    """The typed function trees reference, but do not define, these globals."""
    alu = run_path(str(ROOT / "demo/register_alu.py"))
    enums = {item["name"]: int(item["inner"][0]["value"])
             for decl in tree["inner"] if decl["kind"] == "EnumDecl"
             for item in decl.get("inner", []) if item.get("inner")
             and item.get("name", "").startswith(("OP_ALU", "P_"))}
    if enums["OP_ALU"] != 8:
        raise RuntimeError("unexpected ALU primary opcode")

    def value(node):
        if node["kind"] == "ImplicitCastExpr" and node["castKind"] == "IntegralCast":
            node, = node["inner"]
        if node["kind"] == "IntegerLiteral":
            return int(node["value"])
        if node["kind"] == "DeclRefExpr" and node["referencedDecl"]["kind"] == "EnumConstantDecl":
            return enums[node["referencedDecl"]["name"]]
        raise RuntimeError(f"unexpected ALU initializer {node}")

    for name, expected in (("alu_groups", alu["TABLE"]), ("alu_kinds", alu["MODES"])):
        table, = (d for d in tree["inner"] if d["kind"] == "VarDecl" and d["name"] == name)
        init, = table["inner"]
        if init["kind"] != "InitListExpr" or tuple(map(value, init["inner"])) != expected:
            raise RuntimeError(f"{name} differs from the ALU encoding")


def check_coverage():
    """Check generated definitions and pin the handwritten boundary by file."""
    interpreter = ROOT / "interpreter"
    handwritten = {
        "pages.c": {"rs_page_reads_init", "page_span", "rs_page_instruction", "rs_scan_program"},
        "memory.c": {"rs_stream_segments"},
        "policy.c": {"rs_extension_word"},
        "sha256.h": {"rs_frame_length"},
        "extensions.c": {"trim", "loadpath", "hash_bank", "txget", "digest_framed", "resume_stream"},
    }
    boundary = {}
    units = [interpreter / f"{name}.c" for name in
             ("verify", "memory", "workspace", "values", "hash", "policy", "pages", "extensions")]
    units.append(ROOT / "p2mr-program-compression/z16.c")
    covered = set()
    for unit in units:
        clang = os.environ.get("REGSCRIPT_CLANG", "/usr/bin/clang")
        tree = json.loads(subprocess.check_output([
            clang, "-std=c11", "-D_FORTIFY_SOURCE=0", "-fsyntax-only",
            "-Xclang", "-ast-dump=json", unit]))
        if unit.name == "policy.c":
            check_alu_tables(tree)
        # Clang elides a repeated file name, including in included files.
        path = unit
        for decl in tree["inner"]:
            loc = decl.get("loc", {})
            if "file" in loc:
                path = Path(loc["file"]).resolve()
            if decl["kind"] != "FunctionDecl" or not path.is_relative_to(ROOT):
                continue
            if not any(child["kind"] == "CompoundStmt" for child in decl.get("inner", [])):
                continue
            name = decl["name"]
            source = path.read_bytes()
            region = re.search(rb"/\* BEGIN Lean: " + name.encode() + rb" \*/\n(.*?)\n"
                               rb"/\* END Lean: " + name.encode() + rb" \*/", source, re.S)
            if path.parent == interpreter and not region:
                boundary.setdefault(path.name, set()).add(name)
                continue
            start = decl["range"]["begin"]
            begin = start.get("expansionLoc", start)["offset"]
            loc = decl["range"]["end"]
            end = loc.get("expansionLoc", loc)["offset"]
            if not region or not region.start(1) <= begin <= end < region.end(1):
                raise RuntimeError(f"{path}:{name} has no corresponding generated body")
            covered.add((path, name))
    if boundary != handwritten:
        raise RuntimeError(f"Expected handwritten definitions {handwritten}, got {boundary}")
    # Count included definitions once. Both the verifier and the decoder
    # have a function called field. The portable branch is the same
    # floor_log2 definition built with another preprocessor choice.
    # Extensions.Source checks the six generated handlers with cTree!
    # separately from the release recovery lists.
    groups = {"z16.c": "decoder/", "extensions.c": "extensions/"}
    expected = Counter(groups.get(path.name, "verifier/") + name for path, name in covered)
    report = """import RegScript.Extensions.Source
import RegScript.Verifier.Recovery
import RegScript.Verifier.Helpers
import RegScript.Verifier.Reduction
import RegScript.Zstd.Recovery
open RegScript.CSource.Clang
#eval do
  for body in Release.imports ++ Helpers.imports ++ Reduction.imports do
    IO.println ("verifier/" ++ body.program.name)
  for program in RegScript.RestrictedC.Verifier.ExtensionOps.programs do
    IO.println ("extensions/" ++ program.name)
  for body in RegScript.Zstd.Recovery.imports do
    IO.println ("decoder/" ++ body.program.name)
"""
    output = subprocess.check_output(
        ["lean", "--stdin"], input=report, text=True, cwd=LEAN,
        env=dict(os.environ, LEAN_PATH=str(LEAN / ".lake/build/lib/lean")))
    recovered = Counter(output.splitlines())
    if expected != recovered:
        raise RuntimeError(f"Missing imports {expected - recovered}, "
                           f"unexpected imports {recovered - expected}")
    print(f"Checked generated regions and Lean programs for {len(covered)} release functions.")


def change(text, before, after):
    if text.count(before) != 1:
        raise ValueError(f"Expected one occurrence of {before!r}")
    return text.replace(before, after)


def expect_failure(proof, theorem, env, *additional):
    print(f"Checking rejection in {proof.stem} at {theorem or 'the syntax reader'}")
    result = subprocess.run(["lean", "--json", proof], cwd=proof.parent.parent, env=env,
                            text=True, stdout=subprocess.PIPE)
    messages = map(json.loads, result.stdout.splitlines())
    errors = [m for m in messages if m["severity"] == "error"]
    if result.returncode != 1 or not errors:
        raise RuntimeError(f"Expected Lean to reject the change for {proof.name}\n{result.stdout}")
    error = min(errors, key=lambda m: m["pos"]["line"])
    if theorem is None:
        if "unsupported" not in error["data"]:
            raise RuntimeError(f"Expected unsupported C syntax, got {error}")
        return
    lines = proof.read_text().splitlines()

    def declaration(message):
        preceding = lines[:message["pos"]["line"]]
        return next(line for line in reversed(preceding) if line and not line[0].isspace())

    if f"theorem {theorem} " not in declaration(error):
        raise RuntimeError(f"Expected a proof failure in {theorem}, got {error}")
    for name in additional:
        if not any(f"theorem {name} " in declaration(message) for message in errors):
            raise RuntimeError(f"Expected an independent failure in {name} in {proof.name}")


def check_c(root, env, module, unit, *changes):
    proof = root / "lean/Mutant" / f"{module.replace('/', '')}.lean"
    copyfile(LEAN / "RegScript" / f"{module}.lean", proof)
    check_mutations(root, env, proof, unit, changes)


def check_mutations(root, env, proof, unit, changes):
    subprocess.run(["lean", proof], cwd=root / "lean", env=env, check=True)
    source = root / unit
    original = source.read_text()
    for before, after, theorem in changes:
        source.write_text(change(original, before, after))
        expect_failure(proof, theorem, env)
    source.write_text(original)


def check_access(root, env):
    """Check the new body directly, without comparing it to the old reader."""
    proof = root / "lean/Mutant/ReaderAccess.lean"
    proof.write_text("""import RegScript.CSource.Clang.Access
open RegScript RegScript.CSource RegScript.CSource.Clang
def current := cPrograms! "verify.c" ["rs_peek"]
theorem checked_access : Access.checked current[0].program = true := by rfl
theorem no_comparisons : Access.sites current[0].program = some [] := by rfl
""")
    read = "return r->bytes.data[r->pos];"
    check_mutations(root, env, proof, "interpreter/internal.h", [
        (read, "uint8_t ignored = r->bytes.data[r->bytes.len];\n    " + read, "checked_access"),
        (read, "return *(const uint8_t *)0;", "checked_access"),
        (read, "if (r->bytes.data == NULL) return 0;\n    " + read, "no_comparisons"),
        (read, "return (uint8_t)(uintptr_t)r->bytes.data;", None),
        (read, "uint8_t ignored = *(const uint8_t *)120343340;\n    " + read, None),
    ])


def check_ignored_read(root, env):
    """Only the discarded initializer crosses the shorter span's end."""
    source = root / "interpreter/internal.h"
    original = source.read_text()
    read = "return r->bytes.data[r->pos];"
    # The reference satisfies the static check while contributing zero.
    source.write_text(change(original, read,
        "uint8_t ignored = r->bytes.data[1];\n    return r->bytes.data[r->pos] | (ignored & 0);"))
    proof = root / "lean/Mutant/IgnoredRead.lean"
    copyfile(LEAN / "tests/DiscardedRead.lean", proof)
    subprocess.run(["lean", proof], cwd=root / "lean", env=env, check=True)
    source.write_text(original)


def check_uleb_store(root, env):
    """Rejected digits must leave the output untouched even after an update."""
    source = root / "interpreter/memory.c"
    original = source.read_text()
    source.write_text(change(
        original, "if (shift != 0 && byte == 0) return false;",
        "if (shift != 0 && byte == 0) { *out = value; return false; }"))
    directory = root / "lean"
    memory = LEAN / "RegScript/CSource/Memory"
    imports = directory / "Mutant/MemoryImports.lean"
    # The unmodified reader imports the original memory table as well.
    imports.write_text((memory / "Imports.lean").read_text().replace(
        "Clang.Helpers", "Clang.Mutant"))
    subprocess.run(["lean", "-o", imports.with_suffix(".olean"), imports],
                   cwd=directory, env=env, check=True)
    proof = directory / "Mutant/UlebIR.lean"
    text = change((memory / "UlebIR.lean").read_text(),
                  "import RegScript.CSource.Memory.Imports", "import Mutant.MemoryImports")
    proof.write_text(change(text, "Clang.Helpers.memory", "Clang.Mutant.memory"))
    expect_failure(proof, "step", env)
    source.write_text(original)


def check_rv_images(directory, env):
    """The same helper interfaces must reject different linked instructions."""
    def reject(name, text, proofs, via=()):
        root = directory / "Mutant"
        image = root.joinpath(*name.split(".")).with_suffix(".lean")
        image.parent.mkdir(parents=True, exist_ok=True)
        image.write_text(text)
        subprocess.run(["lean", "-o", image.with_suffix(".olean"), image],
                       cwd=directory, env=env, check=True)

        replacements = {name}

        def redirect(module):
            relative = Path(*module.split(".")).with_suffix(".lean")
            proof = root / relative
            proof.parent.mkdir(parents=True, exist_ok=True)
            source = (LEAN / "RegScript" / relative).read_text()
            updated = re.sub(r"^import RegScript\.([\w.]+)$",
                             lambda m: f"import Mutant.{m[1]}" if m[1] in replacements else m[0],
                             source, flags=re.MULTILINE)
            if updated == source:
                raise ValueError(f"{module} does not import a changed module")
            proof.write_text(updated)
            return proof

        # Later instructions use the same image through these imports.
        for module in via:
            proof = redirect(module)
            subprocess.run(["lean", "-o", proof.with_suffix(".olean"), proof],
                           cwd=directory, env=env, check=True)
            replacements.add(module)
        for module, theorem in proofs:
            expect_failure(redirect(module), theorem, env)

    text = (LEAN / "RegScript/RV/Verifier/Image.lean").read_text()
    # Enter verify_input one word late and compare the ID against 254.
    text = change(text, "0x2c030067", "0x2c430067")
    text = change(text, "0xf0150593", "0xf0250593")
    reject("RV.Verifier.Image", text,
           [("RV.Verifier.Entry", "forward"), ("RV.Verifier.BatchId", "batch_layout")],
           via=("RV.Verifier.Code",))

    text = (LEAN / "RegScript/RV/Load/Image.lean").read_text()
    # Reverse the empty-input branch before the 640-byte stack allocation.
    text = change(text, "0x63, 0x88, 0x08, 0x08", "0x63, 0x98, 0x08, 0x08")
    reject("RV.Load.Image", text, [("RV.Load.Entry", "entry")])

    text = (LEAN / "RegScript/RV/Load/Image.lean").read_text()
    # Invert the unsigned flat header length check at word 27.
    text = change(text, "0x63, 0xe8, 0x58, 0x18", "0x63, 0xf8, 0x58, 0x18")
    reject("RV.Load.Image", text, [("RV.Load.Width", "check_flat")],
           via=("RV.Load.Entry", "RV.Load.Header"))

    text = (LEAN / "RegScript/RV/Load/Image.lean").read_text()
    # Reverse the count-minus-one limit check and the byte-one shortcut.
    text = change(text, "0x63, 0xfa, 0xc3, 0x0c", "0x63, 0xea, 0xc3, 0x0c")
    text = change(text, "0x63, 0xf6, 0xc5, 0x1a", "0x63, 0xe6, 0xc5, 0x1a")
    # Read the second jump's high byte from the low byte's address,
    # and require both final conditions instead of accepting either.
    text = change(text, "0x83, 0x47, 0x37, 0x00", "0x83, 0x47, 0x27, 0x00")
    text = change(text, "0x33, 0x65, 0xb5, 0x00", "0x33, 0x75, 0xb5, 0x00")
    reject("RV.Load.Image", text,
           [("RV.Load.Sizes", "extract_step"), ("RV.Load.Marker", "single_marker"),
            ("RV.Load.JumpRead", "read_step"), ("RV.Load.Fourth", "final_step")],
           via=("RV.Load.Entry", "RV.Load.Header", "RV.Load.Width", "RV.Load.Reject",
                "RV.Load.Count", "RV.Load.Word"))

    text = (LEAN / "RegScript/RVImage.lean").read_text()
    # Read the second tape byte at offset two instead of one.
    text = change(text, "0x03, 0x46, 0x16, 0x00", "0x03, 0x46, 0x26, 0x00")
    # Change the first position store from SD to SW.
    text = change(text, "0x23, 0x38, 0x05, 0x01", "0x23, 0x28, 0x05, 0x01")
    reject("RVImage", text, [("RVSlot", "execute"), ("RVUlebExec", "execute")])

    text = (LEAN / "RegScript/RVLeaves.lean").read_text()
    # Store only a halfword of the remaining budget.
    text = change(text, "0x23, 0x2a, 0xe5, 0x00", "0x23, 0x1a, 0xe5, 0x00")
    # Return instead of transferring to the visitor in t1.
    text = change(text, "0x67, 0x00, 0x03, 0x00", "0x67, 0x80, 0x00, 0x00")
    # Shift the rounded prefix size by 10 instead of 11 when counting pages.
    text = change(text, "0x1b, 0x57, 0xb7, 0x00", "0x1b, 0x57, 0xa7, 0x00")
    # Truncate the incoming page number to a byte when installing its owner.
    text = change(text, "0x23, 0x1c, 0xc7, 0x00", "0x23, 0x0c, 0xc7, 0x00")
    # Decrement a repeat distance by two instead of one.
    text = change(text, "0x1b, 0x05, 0xf5, 0xff", "0x1b, 0x05, 0xe5, 0xff")
    reject("RVLeaves", text, [("RVOffset", "run_offset"),
                             ("RVCharge", "debit_exec"), ("RVAdvance", "execute"),
                             ("RVPrefixMachine", "execute"), ("RVDestination", "execute")],
           via=("RV.Charge.Units",))

    text = (LEAN / "RegScript/RVLinkedImages.lean").read_text()
    # Add four to skip_vector's first JALR displacement, skipping rs_take's entry.
    text = change(text, "0xe7, 0x80, 0x40, 0x04", "0xe7, 0x80, 0x80, 0x04")
    # ADDW computes a future source instead of subtracting the match distance.
    text = change(text, "0x3b, 0x06, 0x95, 0x40", "0x3b, 0x06, 0x95, 0x00")
    reject("RVLinkedImages", text, [("RVVector", "execute_start"),
                                    ("RV.Match.Lookup", "sourceStart")])

    text = (LEAN / "RegScript/RVLinkedImages.lean").read_text()
    # Subtract the copied prefix at the return from the growth memcpy.
    text = change(text, "0x3b, 0x8b, 0x6a, 0x01", "0x3b, 0x8b, 0x6a, 0x41")
    # Store only the low half of the updated position.
    text = change(text, "0x23, 0x24, 0xb9, 0x00", "0x23, 0x14, 0xb9, 0x00")
    reject("RVLinkedImages", text, [("RV.Match.Grow", "growBranch"),
                                    ("RV.Match.Advance", "advance_step")],
           via=("RV.Match.Lookup", "RV.Match.Frame"))

    text = (LEAN / "RegScript/RVLinkedImages.lean").read_text()
    # At word 37 move only the visitor JALR link from ra to t0.
    head, rest = text.split("def copyLiteralsBytes")
    text = change(head, "0xe7, 0x00, 0x07, 0x00", "0xe7, 0x02, 0x07, 0x00")
    text += "def copyLiteralsBytes" + rest
    reject("RVLinkedImages", text, [("RV.Match.Visit", "visitor_step")],
           via=("RV.Match.Lookup", "RV.Match.Frame", "RV.Match.Advance"))

    text = (LEAN / "RegScript/RVLinkedImages.lean").read_text()
    # Save ra at sp+48, where the next spill overwrites it.
    text = change(text, "0x23, 0x3c, 0x11, 0x02", "0x23, 0x38, 0x11, 0x02")
    # Read the next Huffman table entry by adding two to the LHU displacement.
    text = change(text, "0x83, 0xdf, 0x0f, 0x40", "0x83, 0xdf, 0x2f, 0x40")
    # Invert the unsigned branch that rejects a group exceeding the bit budget.
    text = change(text, "0x63, 0xe2, 0xd3, 0x05", "0x63, 0xf2, 0xd3, 0x05")
    reject("RVLinkedImages", text, [("RV.Copy.Frame", "prologue"),
                                    ("RV.Copy.Symbol", "symbol_step"),
                                    ("RV.Copy.Chunk", "reload_step")],
           via=("RV.Copy.Image", "RV.Copy.Region"))

    text = (LEAN / "RegScript/RVLinkedImages.lean").read_text()
    # Reverse the initial zero-length branch in emit_literals.
    text = change(text, "0x63, 0x82, 0x06, 0x56", "0x63, 0x92, 0x06, 0x56")
    # Only the paged copy now reads from the next Huffman entry.
    text = change(text, "0x03, 0x53, 0x03, 0x40", "0x03, 0x53, 0x23, 0x40")
    reject("RVLinkedImages", text, [("RV.Emit.Frame", "begin_emit"),
                                    ("RV.Emit.Rename", "checked")],
           via=("RV.Copy.Image", "RV.Copy.Region", "RV.Emit.Image"))


def change_handler(text, name, before, after):
    """Confine a mutation to one generated function, even for shared loops."""
    start = text.index(f"def {name} : Program :=")
    end = text.index("\ndef ", start)
    return text[:start] + change(text[start:end], before, after) + text[end:]


def change_values(text):
    # Use independently valid constants and expressions. Every decoder
    # must still succeed before the corresponding semantic proof fails.
    text = change_handler(text, "field", "next := 1", "next := 0")
    text = change_handler(text, "rsPackedSlice", ".convert .integral sz (.num 8 i)]]))",
                          ".convert .integral sz (.num 4 i)]]))")
    text = change_handler(text, "digits", "bits := 8", "bits := 4")
    text = change_handler(text, "writeUint", "shift := 8", "shift := 4")
    text = change_handler(text, "readUint", "shift := 8", "shift := 4")
    text = change_handler(text, "joinBits", "limit := 64", "limit := 63")
    text = change_handler(text, "join", "start := 0", "start := 1")
    text = change_handler(text, "verifyEqual", "width := 8", "width := 4")
    # Charge the right side even when the left side is larger.
    text = change_handler(text, "verifyEqual", "greater := .left", "greater := .right")
    text = change_handler(text, "sighash", "cost := 25", "cost := 8")
    text = change_handler(text, "sighash", "bias := 4", "bias := 3")
    return change_handler(text, "sighash", "width := 32", "width := 8")


def change_hash(text):
    text = change_handler(text, "readInteger", "limit := 8", "limit := 4")
    text = change_handler(text, "putBe", "putBeHandler 8", "putBeHandler 1")
    text = change_handler(text, "totalLength", "totalLengthHandler 0", "totalLengthHandler 1")
    text = change_handler(text, "hashVector", "hashVectorHandler 1024", "hashVectorHandler 64")
    text = change_handler(text, "digestChain", "initial := 0", "initial := 1")
    text = change_handler(text, "chain", "parts := 62", "parts := 64")
    text = change_handler(text, "path", "levels := 127", "levels := 63")
    text = change_handler(text, "path", "leafCount := 4", "leafCount := 5")
    return change_handler(text, "path", "shift := 1", "shift := 2")


def change_policy(text):
    # Reversing both traversals preserves their mutual round trip.
    # Check each one against its specified byte order independently.
    text = change(text, "readOrder : WordOrder := ⟨8, true⟩", "readOrder : WordOrder := ⟨8, false⟩")
    text = change(text, "writeOrder : WordOrder := ⟨8, false⟩", "writeOrder : WordOrder := ⟨8, true⟩")
    text = change_handler(text, "truth", ".ret (.convert .truth b .yes)", ".ret (.convert .truth b .no)")
    text = change_handler(text, "byteop", "fill := 0", "fill := 1")
    text = change_handler(text, "byteop", "fromEnd := 1", "fromEnd := 0")
    text = change_handler(text, "byteop", "xor := .xor", "xor := .and")
    text = change_handler(text, "scriptNumber", "shift := 8", "shift := 4")
    text = change_handler(text, "encodeScriptNumber", "shift := 8", "shift := 4")
    text = change_handler(text, "timelock", "bytes := 5", "bytes := 4")
    text = change_handler(text, "timelock", "threshold := 500000000", "threshold := 1")
    text = change_handler(text, "timelock", "clock := 22", "clock := 31")
    text = change_handler(text, "loadCurve", "fields := 6", "fields := 5")
    text = change_handler(text, "schnorr", "first := .key", "first := .message")
    text = change_handler(text, "schnorr", "messageWidth := 32", "messageWidth := 8")
    text = change_handler(text, "schnorr", "p521Price := 2999", "p521Price := 199")
    text = change_handler(text, "wordBoundary", "narrow := 4", "narrow := 8")
    return change_handler(text, "wordBoundary", "lastFormat := 2", "lastFormat := 1")


def check_public_entry(directory, env):
    """Require each stage to catch a semantic change even with matching C."""
    compiled = {}

    def scratch(name):
        path = directory / "Mutant" / name.replace("/", "")
        text = (LEAN / ("RegScript" if name != "GenerateC.lean" else "") / name).read_text()
        for module, mutant in compiled.items():
            text = text.replace(f"import RegScript.{module}\n", f"import Mutant.{mutant}\n")
        text = text.replace("Verifier.Walk", "Verifier.Changed")
        text = text.replace("Verifier.Batch", "Verifier.ChangedBatch")
        text = text.replace("Verifier.Stack", "Verifier.ChangedStack")
        if name == "Verifier/Programs/Stack.lean":
            text = text.replace("Batch.BatchRules", "ChangedBatch.BatchRules")
            text = text.replace("Batch.batchRules", "ChangedBatch.batchRules")
        text = text.replace("Verifier.Value", "Verifier.ChangedValue")
        text = text.replace("Verifier.Hash", "Verifier.ChangedHash")
        text = text.replace("Verifier.Policy", "Verifier.ChangedPolicy")
        if name.startswith(("CSource/Value/", "CSource/Hash/", "CSource/Policy/")):
            # Unchanged supporting modules can still import the originals.
            text = re.sub(r"(?<!\.)\b(Value|Hash|Policy)\.", r"Changed\1.", text)
        if name == "CursorPrograms.lean":
            text = change(text, ".checkSpan, .borrow, .skip", ".checkSpan, .skip, .borrow")
            text = change(text, ".checkByte, .loadAndIncrement", ".loadAndIncrement, .checkByte")
            text = change(text, ".checkCount, .save, .advance", ".checkCount, .advance, .save")
        if name == "CSource/Memory/CompactRun.lean":
            # Discard only the noncanonical store, preserving every
            # caller-visible successful read and every rejection bit.
            text = change(text, "some v.toNat⟩",
                          "if p.minimum.eval width ≤ v.toNat then some v.toNat else none⟩")
        if name == "CellPrograms.lean":
            text = change(text, "externalCell := CellLimit.exceeds", "externalCell := CellLimit.reaches")
        if name == "Verifier/Programs/Workspace.lean":
            text = change(text, '(.arrow "resident_slots" u (.load w)) (.load slots)',
                          '(.arrow "resident_slots" u (.load w)) (.load width)')
            test = '(.op "==" i\n              (.convert .integral u (.load (.arrow "error"'
            text = change(text, test, test.replace("==", "!="))
        if name == "MemoryPrograms.lean":
            text = change(text, "⟨0x80, 0xbf, 0, 64, 8⟩", "⟨0x81, 0xbf, 0, 64, 4⟩")
        if name == "DequeOps.lean":
            text = change(text, "0xff, 0xa0, 4, 15, 8, 8", "0xfe, 0xa0, 4, 8, 8, 4")
            # Swap COUNT bytes 1 and 3 without changing the low byte or zero padding.
            text = change(text, "some 8, some 16, some 24", "some 24, some 16, some 8")
        if name == "Verifier/Programs/Value.lean":
            text = change_values(text)
        if name == "HashPricing.lean":
            # Nat subtraction still gives the right answer at zero.
            # The unsigned C subtraction wraps before the size_t cast.
            text = change(text, "choose .rounds (bin .sub (var .rounds) (lit 1)) (lit 0)",
                          "bin .sub (var .rounds) (lit 1)")
        if name == "Verifier/Programs/Hash.lean":
            text = change_hash(text)
        if name == "Verifier/Programs/Policy.lean":
            text = change_policy(text)
        if name == "Verifier/Programs/Batch.lean":
            text = change(text, 'callFree [(.convert .bit "void *" (.load owned))]',
                          'callFree [(.convert .bit "void *" (.load storage))]')
            text = change(text, '(.enumVal "RS_WORKSPACE_ALLOCATION")',
                          '(.enumVal "RS_WORKSPACE_OK")')
            cursors = '(.update "+=" u u (.arrow "cursor_count" u (.load d)) (.load cursors))'
            text = change(text, cursors, cursors.replace("+=", "-="))
            text = change(text, "shift := 1", "shift := 2")
            text = change(text, "dispatch := [.debit 1, .increment]",
                          "dispatch := [.increment, .debit 1]")
            text = change(text, "argumentUnit := 8", "argumentUnit := 4")
            text = change(text, "clearByte := 0", "clearByte := 1")
            marker = '(.convert .integral u (.enumVal "SUCCESS_MARKER"))'
            text = change(text, marker, marker.replace("SUCCESS_MARKER", "INVALID"))
            text = change(text, '(.enumVal "MAX_IF")', '(.enumVal "MAX_REPEAT")')
            slots = '(.op ">=" i (.load (.arrow "call_count" u (.load d)))'
            text = change(text, slots, slots.replace(">=", ">"))
            batch = '(.load header) (.convert .integral u (.hex 0x5d i))'
            text = change(text, batch, batch.replace("0x5d", "0x5e"))
            bound = '(.op ">=" i (.convert .integral u (.load id))'
            text = change(text, bound, bound.replace(">=", ">"))
            result = ('(.call b callCallDequeRoutine [.load m, .load s, .load vDef, .load batch]))\n'
                      '                      (.enumVal "COMPLETE")')
            text = change(text, result, result.replace("COMPLETE", "INVALID"))
            count = '(.op "-" u (.load (.dot "depth" u s)) (.load (.dot "loops" u s)))'
            text = change(text, count, count.replace("-", "+"))
            peak = '(.op ">" i (.load conditionals) (.load (.arrow "conditionals" u (.load vDef))))'
            text = change(text, peak, peak.replace(">", "<"))
            text = change(text, "lookback := 1", "lookback := 2")
            text = change(text, "lengthBytes := 2", "lengthBytes := 1")
            guard = '(.op "||" i\n            (.convert .integral i (.load (.dot "has_arrays" b d)))'
            text = change(text, guard, guard.replace("||", "&&"))
            text = change(text, '(.call "void *" callCalloc\n'
                          '                        [(.convert .integral "unsigned long" (.num 1 i)), (.load size)])',
                          '(.call "void *" callMalloc [(.load size)])')
        if name == "CSource/Header/PolicyPaths.lean":
            # Reparse the regenerated switch without changing the reference
            # services or the symbolic equations for the four path types.
            text = text.replace("table.paths", "changed.paths")
            text = change(text, "private def paths :", """def scan := cPrograms! "verify.c" ["scan_policy"]
check_clang_table scan 1 as scan_read
private def changed := (decode scan[0].program).get (by rfl)

private def paths :""")
        if name == "Verifier/Programs/Walk.lean":
            length = ('(.op "&&" i\n                        (.convert .integral i\n'
                      '                          (.call b callRsCompact')
            text = change(text, length, length.replace("&&", "||"))
            text = change(text, '(.op "*" u (.num 6 u)', '(.op "*" u (.num 5 u)')
            three = '(.op "=" u arity (.convert .integral u (.num 3 i)))'
            text = change(text, three, three.replace("num 3", "num 2"))
            default = '(.fallback (.ret (.convert .integral "Outcome" (.enumVal "SUCCESS_MARKER"))))'
            text = change(text, default, default.replace("SUCCESS_MARKER", "COMPLETE"))
            assign = ('(.arrow "ordinal" w8 (.load m))\n'
                      '            (.unary "++" w8 (.unary "*" w8 (.load ordinal)))')
            swapped = ('(.unary "*" w8 (.load ordinal))\n'
                       '            (.unary "++" w8 (.arrow "ordinal" w8 (.load m)))')
            text = change(text, assign, swapped)
            # The 0x50 repeat header and the instruction dispatch share the debit.
            packed, walk = text.split("def walkHeader : Program :=")
            shift = '(.op ">>" i (.convert .integral i (.load header)) (.num 4 i))'
            packed = change(packed, shift, shift.replace("num 4", "num 3"))
            debit = '(.call b callDebit [.load m, .convert .integral sz (.num 1 i)])'
            walk = change(walk, debit, debit.replace("num 1", "num 2"))
            packed = change(packed, '(.convert .integral sz (.load count))',
                          '(.convert .integral sz (.load vPrefix))')
            result = '(.cond i (.convert .integral i (.load ok)) (.enumVal "COMPLETE") (.enumVal "INVALID"))'
            packed = change(packed, result, result.replace("INVALID", "SUCCESS_MARKER"))
            path_width = '(.designator "[OP_PATH]" (.convert .integral w8 (.num 5 i)))'
            packed = change(packed, path_width, path_width.replace("num 5", "num 4"))
            repeat_op = '.branch (.op "==" i (.load op) (.convert .integral u (.enumVal "OP_REPEAT")))'
            policy_op = '(.op "==" i (.load op) (.convert .integral u (.enumVal "OP_POLICY")))'
            for test in (repeat_op, policy_op):
                packed = change(packed, test, test.replace("==", "!="))
            marker = '(.op "==" i (.load op) (.convert .integral u (.num 15 i)))'
            packed = change(packed, marker, marker.replace("num 15", "num 14"))
            restore = '(.op "<=" i (.load header) (.convert .integral u (.hex 0x5e i)))'
            packed = change(packed, restore, restore.replace("0x5e", "0x5c"))
            reserved = '(.op "==" i (.load dst) (.convert .integral u (.enumVal "RS_REGISTERS"))'
            packed = change(packed, reserved, reserved.replace("==", "!="))
            complete = ('callRsDequeOp\n'
                        '                          [.load m, .load r, .convert .integral u (.load kind), .load dst]))))\n'
                        '                    (.enumVal "COMPLETE")')
            bank = '.convert .integral u (.load kind), .load dst'
            packed = change(packed, complete, complete.replace("COMPLETE", "INVALID").replace(
                bank, '.load dst, .convert .integral u (.load kind)'))
            packed = change(packed, 'callRsBaseOp [.load m, .load r, .load op, .load dst]',
                            'callRsBaseOp [.load m, .load r, .load dst, .load op]')
            policy = 'callRsPolicyOp\n                  [.load m, .load r, '
            packed = change(packed, policy + bank, policy + '.load dst, .convert .integral u (.load kind)')
            branch = '(.op ">=" i\n                          (.group\n                            (.op "-" u'
            packed = change(packed, branch, branch.replace(">=", ">"))
            loop = '(.op ">=" i (.load (.arrow "loops" u (.load s)))'
            walk = change(walk, loop, loop.replace(">=", ">"))
            length = '(.op ">" i (.convert .integral sz (.load length))'
            walk = change(walk, length, length.replace(">", ">="))
            fee = 'callChargeRepeat [.load m, .load length]'
            walk = change(walk, fee, fee.replace("length", "last_ordinal"))
            walk = change(walk, '.load last_ordinal,\n              .load length,',
                          '.load length,\n              .load last_ordinal,')
            packed = change(packed, '.load yesSize,\n                        .load noSize,',
                            '.load noSize,\n                        .load yesSize,')
            text = packed + 'def walkHeader : Program :=' + walk
            age = '(.op "!=" i (.convert .integral i (.load age)) (.hex 0xff i))'
            text = change(text, age, age.replace("0xff", "0xfe"))
            visits = '(.convert .integral i (.load scan))\n                          (.num 1 i)'
            text = change(text, visits, visits.replace(".num 1", ".num 0"))
            extra = ('(.convert .integral i (.cast .integral w16 (.load lastOrdinal)))\n'
                     '                            (.num 1 i)')
            text = change(text, extra, extra.replace(".num 1", ".num 0"))
            for arm in ("yesSize", "noSize"):
                test = f'(.op ">" i\n            (.load {arm})'
                text = change(text, test, test.replace(">", ">="))
            truth = '(.load (.dot "len" sz condition))\n                    (.convert .integral sz (.num 8 i))'
            text = change(text, truth, truth.replace("num 8", "num 1"))
            text = change(text, '(.load enterTrue)) (.load split) (.load resume)',
                          '(.load enterTrue)) (.load resume) (.load split)')
            text = change(text, "startHandler Driver.startBody",
                          "startHandler { Driver.startBody with position := 1 }")
            text = change(text, "driverHandler Driver.driver",
                          "driverHandler { Driver.driver with compareWith := .complete }")
            text = change(text, '(.arrow "parent_end" w32 (.load f))',
                          '(.arrow "resume" w32 (.load f))')
            text = change(text, "(.num entryRules.failedBalance.toNat i)", "(.num 1 i)")
            text = change(text, '(.op "==" i (.load vI) (.convert .integral sz (.num 1 i)))',
                          '(.op "==" i (.load vI) (.convert .integral sz (.num 0 i)))')
            text = change(text, "(.load program),\n                (.load control),",
                          "(.load control),\n                (.load program),")
            text = change(text, "(.num entryRules.divisor i)", "(.num 4 i)")
            text = change(text, "(.num headerRules.bankMask i)", "(.num 128 i)")
            text = change(text, "Reservation.driver.program",
                          "({Reservation.driver with initialTotal := 1}).program")
        path.write_text(text)
        return path

    def compile_module(name):
        print(f"Compiling modified {name}")
        path = scratch(name)
        subprocess.run(["lean", "-o", path.with_suffix(".olean"), path],
                       cwd=directory, env=env, check=True)
        compiled[name.removesuffix(".lean").replace("/", ".")] = path.stem

    compile_module("CursorPrograms.lean")
    compile_module("CompactProgram.lean")
    compile_module("CellPrograms.lean")
    compile_module("Verifier/Programs/Workspace.lean")
    compile_module("MemoryPrograms.lean")
    compile_module("DequeOps.lean")
    compile_module("Verifier/Programs/Walk.lean")
    compile_module("Verifier/Programs/Batch.lean")
    compile_module("Verifier/Programs/Stack.lean")
    compile_module("Verifier/Programs/Value.lean")
    compile_module("HashPricing.lean")
    compile_module("Verifier/Programs/Hash.lean")
    compile_module("Verifier/Programs/Policy.lean")
    subprocess.run(["lean", "--run", scratch("GenerateC.lean")],
                   cwd=directory, env=env, check=True)
    # The printed C and the predicted tree still agree. Only executing
    # the imported statements reveals the independent mistakes.
    compile_module("Verifier/Source/Workspace.lean")
    compile_module("CSource/Workspace/Recover.lean")
    compile_module("CSource/Workspace/Values.lean")
    expect_failure(scratch("CSource/Workspace/Allocation.lean"), "create_eq", env)
    compile_module("CSource/Workspace/Cleanup.lean")
    expect_failure(scratch("CSource/Workspace/Finish.lean"), "resident_finish", env, "finish_eq")
    compile_module("HashPricingTrees.lean")
    compile_module("CSource/Charge/Price.lean")
    compile_module("CSourceCompute.lean")
    compile_module("CSource/Charge/Arithmetic.lean")
    expect_failure(scratch("CSource/Charge/PriceBounds.lean"), "declared_chain_safe", env)
    # Execute the regenerated helpers against the original reference
    # operations before replacing the cursor modules for the decoder.
    compile_module("CSource/Memory/Imports.lean")
    expect_failure(scratch("CSource/Memory/CursorProof.lean"), "byte_eq", env, "span_eq")
    compile_module("CursorTrees.lean")
    compile_module("CSource/Memory/Cursor.lean")
    expect_failure(scratch("ZstdPrimitives.lean"), "take_cursor", env)
    compile_module("CSource/Memory/CompactRun.lean")
    expect_failure(scratch("CSource/Memory/CompactCursor.lean"), "long_eq", env)
    compile_module("CellTrees.lean")
    compile_module("CSource/Memory/Cells.lean")
    expect_failure(scratch("CSourceWrite.lean"), "resident_replaces", env, "call_eq")
    compile_module("MemoryTrees.lean")
    compile_module("CSource/Memory/Write.lean")
    compile_module("CSource/Memory/Segments.lean")
    compile_module("CSourceMemoryLayout.lean")
    compile_module("CSourceMemoryServices.lean")
    expect_failure(scratch("CSourceReleaseSegments.lean"), "append_eq", env, "segmentList_eq")
    compile_module("DequeOpTrees.lean")
    compile_module("BankSource.lean")
    compile_module("CSource/Bank/Decode.lean")
    compile_module("CSource/Bank/Program.lean")
    expect_failure(scratch("CSourceDeclaredBankOps.lean"), "address_eq", env,
                   "age_eq", "countWord_eq", "bankOp_eq")
    compile_module("Verifier/Source/Value.lean")
    compile_module("Verifier/Source/Hash.lean")
    compile_module("Verifier/Source/Unsigned.lean")
    compile_module("Verifier/Source/Policy.lean")
    expect_failure(scratch("CSource/Policy/Unsigned.lean"), "read_layout", env, "write_layout")
    expect_failure(scratch("CSource/Policy/Truth.lean"), "decoded", env, "round_trip")
    expect_failure(scratch("CSource/Policy/Bytes.lean"), "padding", env, "reversed", "operators")
    expect_failure(scratch("CSource/Policy/Number.lean"), "geometry", env)
    expect_failure(scratch("CSource/Policy/Encode.lean"), "layout", env)
    expect_failure(scratch("CSource/Policy/Timelock.lean"), "number", env, "boundary", "fields")
    expect_failure(scratch("CSource/Policy/Load.lean"), "loading_eq", env)
    expect_failure(scratch("CSource/Policy/Schnorr.lean"), "arguments", env, "widths", "prices")
    expect_failure(scratch("CSource/Policy/Boundary.lean"), "load_width", env, "format_limit")
    expect_failure(scratch("CSource/Value/Read.lean"), "shared", env, "byte_step")
    expect_failure(scratch("CSource/Value/Write.lean"), "byte_step", env, "shared")
    expect_failure(scratch("CSource/Value/Field.lean"), "geometry", env)
    expect_failure(scratch("CSource/Value/Digits.lean"), "bounds", env)
    expect_failure(scratch("CSource/Value/Slice.lean"), "charge", env)
    expect_failure(scratch("CSource/Value/JoinBits.lean"), "fields", env)
    expect_failure(scratch("CSource/Value/Join.lean"), "initial", env)
    expect_failure(scratch("CSource/Value/Compare.lean"), "width", env, "measured_eq")
    expect_failure(scratch("CSource/Value/Sighash.lean"), "charge", env, "slot_ranges", "digest_width")
    expect_failure(scratch("CSource/Hash/Vector.lean"), "initial", env, "limits")
    expect_failure(scratch("CSource/Hash/Rounds.lean"), "layout", env)
    expect_failure(scratch("CSource/Hash/Chain.lean"), "layout", env)
    expect_failure(scratch("CSource/Hash/Path.lean"), "inputs", env, "first", "rounds")
    compile_module("Verifier/Source/BankScan.lean")
    compile_module("Verifier/Source/PackedWalk.lean")
    compile_module("Verifier/Source/Walk.lean")
    expect_failure(scratch("CSource/Header/PolicyPaths.lean"), "literal", env,
                   "marker", "fixed", "curve")
    expect_failure(scratch("CSource/Walk/Driver.lean"), "initial_eq", env, "driver_eq")
    expect_failure(scratch("CSource/Walk/Step.lean"), "body_eq", env)
    expect_failure(scratch("CSource/Walk/Repeat/IR.lean"), "revisit", env)
    compile_module("CSource/Header/Packed.lean")
    compile_module("CSource/Header/Arms.lean")
    compile_module("CSource/Header/Calls.lean")
    compile_module("CSource/Header/CallPlan.lean")
    expect_failure(scratch("CSource/Header/Dispatch.lean"), "split_eq", env,
                   "repeat_eq", "policy_eq", "marker_eq", "paid_eq")
    expect_failure(scratch("CSource/Header/Bank.lean"), "allowed", env, "arguments_eq", "result_eq")
    expect_failure(scratch("CSource/Header/Ordinary.lean"), "base_args", env, "policy_args")
    expect_failure(scratch("CSource/Header/Control.lean"), "loop_limit", env,
                   "branch_limit", "too_long", "charge_eq", "loop_args", "branch_args")
    compile_module("CSource/Header/BaseRead.lean")
    compile_module("CSource/Header/BaseSwitch.lean")
    expect_failure(scratch("CSourceScanBase.lean"), "widths", env,
                   "vector_order", "result_eq")
    expect_failure(scratch("CSource/Header/BankRead.lean"), "fields", env)
    compile_module("CSource/Frame/BranchIR.lean")
    expect_failure(scratch("CSource/Frame/RepeatIR.lean"), "scan", env, "active")
    expect_failure(scratch("CSource/Frame/BranchProof.lean"), "yes_fits", env,
                   "no_fits", "packedCondition_eq", "install_eq")
    expect_failure(scratch("CSource/Public/Entries.lean"), "pooled_source", env)
    compile_module("CSourceVerifierInput.lean")
    compile_module("CSource/Witness/Loop.lean")
    compile_module("CSource/Witness/Prefix.lean")
    expect_failure(scratch("CSource/Witness/Read.lean"), "steps", env)
    compile_module("CSource/Witness/Operands.lean")
    compile_module("CSource/Witness/Select.lean")
    expect_failure(scratch("CSource/Witness/Tests.lean"), "callback", env)
    compile_module("CSource/Declared/Plan.lean")
    compile_module("CSource/Declared/Return.lean")
    expect_failure(scratch("CSource/Declared/Run.lean"), "invoke_eq", env)
    compile_module("CSourceReserve.lean")
    for part in ("Operands", "Plan", "Resolve", "Scan", "Settlement"):
        compile_module(f"CSource/Reserve/{part}.lean")
    expect_failure(scratch("CSource/Reserve/Entry.lean"), "run_eq", env)
    compile_module("CSourceDequeHeader.lean")
    expect_failure(scratch("CSource/Directory/Header.lean"), "plan_eq", env)
    compile_module("Verifier/Source/Batch.lean")
    compile_module("Verifier/Source/Stack.lean")
    # Rebuild the actual release table from the edited C. The batch
    # consumers must select the changed definitions by name.
    compile_module("Verifier/Imports.lean")
    compile_module("CSource/Dispatch/Table.lean")
    compile_module("CSource/Dispatch/Resolution.lean")
    compile_module("CSource/Batch/Parser.lean")
    compile_module("CSource/Batch/Code.lean")
    expect_failure(scratch("CSource/Batch/Peak.lean"), "update_eq", env)
    compile_module("CSource/Batch/Decode.lean")
    expect_failure(scratch("CSource/Header/Batch.lean"), "allows_eq", env, "result_eq")
    expect_failure(scratch("CSource/Header/Invoke.lean"), "outside_eq", env, "result_eq")
    compile_module("CSource/Batch/Read.lean")
    compile_module("CSource/Batch/Scan.lean")
    expect_failure(scratch("CSource/Batch/Age.lean"), "change_eq", env)
    expect_failure(scratch("CSource/Batch/Execution.lean"), "delta_eq", env,
                   "dispatch_eq", "loadArgument_eq")
    expect_failure(scratch("CSource/Walk/Scan.lean"), "branch_eq", env, "conditionals_eq")
    expect_failure(scratch("CSource/Walk/Call.lean"), "available", env, "allows_eq")
    compile_module("CSourceDequeControl.lean")
    compile_module("CSource/Directory/Plan.lean")
    expect_failure(scratch("CSource/Workspace/BankError.lean"), "bankError_eq", env)
    expect_failure(scratch("CSource/Directory/Control.lean"), "routine_decision", env,
                   "scan_eq", "cursorFill_eq", "owns_eq", "allocate_eq", "release_eq")
    compile_module("CSource/Directory/Banks.lean")
    expect_failure(scratch("CSource/Directory/Placement.lean"), "fields", env)
    compile_module("CSource/Directory/Routines.lean")
    expect_failure(scratch("CSource/Directory/Lengths.lean"), "lookback_eq", env)


def program_mutants(directory, env, edit):
    # Redirect the generator and its consumers to the same edited programs.
    compiled = {}

    def scratch(file):
        # Programs/Walk and Source/Walk have the same file name.
        path = directory / "Mutant" / "".join(file.relative_to(LEAN).parts)
        text = file.read_text()
        for module, mutant in compiled.items():
            text = text.replace(f"import RegScript.{module}\n", f"import Mutant.{mutant}\n")
        path.write_text(edit(file, text))
        return path

    def compile_module(module):
        print(f"Compiling modified {module}.lean")
        path = scratch(LEAN / "RegScript" / f"{module}.lean")
        subprocess.run(["lean", "-o", path.with_suffix(".olean"), path],
                       cwd=directory, env=env, check=True)
        compiled[module.replace("/", ".")] = path.stem

    return scratch, compile_module


def check_formals(directory, env):
    """Swap same-typed parameters without changing any call or statement."""
    switches = {"Value.lean": ("rsBaseOp", "op"), "Hash.lean": ("rsHashOp", "op"),
                "Policy.lean": ("rsPolicyOp", "kind")}

    def edit(file, text):
        if file.parent.name == "Programs" and file.name in switches:
            handler, selector = switches[file.name]
            return change_handler(text, handler,
                                  f'(.named "{selector}" u), (.named "dst" u)',
                                  f'(.named "dst" u), (.named "{selector}" u)')
        if file.name == "HashPricing.lean":
            return change(text, '"declared_chain_work", chainArgs',
                          '"declared_chain_work", [.pre, .parts, .rounds, .size, .width]')
        return text

    scratch, compile_module = program_mutants(directory, env, edit)
    for module in ("HashPricing", "Verifier/Programs/Value", "Verifier/Programs/Hash",
                   "Verifier/Programs/Policy"):
        compile_module(module)
    subprocess.run(["lean", "--run", scratch(LEAN / "GenerateC.lean")],
                   cwd=directory, env=env, check=True)
    # Recovery must still agree with the generator before the independent
    # calling conventions reject the changed declarations.
    compile_module("HashPricingTrees")
    compile_module("CSource/Charge/Price")
    expect_failure(scratch(LEAN / "RegScript/CSourceCompute.lean"), "signatures", env, "chain_eq")
    for module in ("Verifier/Source/Value", "Verifier/Source/Hash",
                   "Verifier/Source/Unsigned", "Verifier/Source/Policy",
                   "Verifier/Imports", "Verifier/Projection", "Verifier/Recovery",
                   "CSource/Dispatch/Table", "CSource/Dispatch/Switch"):
        compile_module(module)
    dispatch = LEAN / "RegScript/CSource/Dispatch"
    expect_failure(scratch(dispatch / "Base.lean"),
                   "switch_projection : Recovered Value.rsBaseOp", env,
                   "switch_projection : Recovered Hash.rsHashOp")
    expect_failure(scratch(dispatch / "Policy.lean"), "switch_projection", env)


def check_programs(directory, env):
    def edit(file, text):
        if file == LEAN / "RegScript/Verifier/Programs/Walk.lean":
            # Run separately from the changed ordinal assignment. Either
            # change can break the revisit proof.
            decrement = '(.unary "--" w16 (.arrow "visits_left" w16 (.load f)))'
            text = change(text, decrement, decrement.replace(".unary", ".post"))
        if file.name == "BlockPrograms.lean":
            # Keep the alphabet size, sum and generator round trip intact.
            text = change(text, "[4, 3, 2, 2,", "[3, 4, 2, 2,")
        if file.name == "OperandPrograms.lean":
            text = change(text, "[.setPosition, .setFlags 0]", "[.setPosition, .setFlags 1]")
        if file.name == "ChargePrograms.lean":
            # Keep the generator's own reduction lemma consistent. The
            # independent fixed-width and release pricing proofs must fail.
            text = change(text, "(.add .length .width)", "(.add .length .length)")
            text = change(text, "(n + width - 1) / width", "(n + n - 1) / width")
            text = change(text, ".sub .remaining, .add .spent", ".sub .remaining, .add .remaining")
        if file.name == "ReaderPrograms.lean":
            text = change(text, "(.lit 15)", "(.lit 14)")
            # Both thresholds are wrong. The subexpression 0 - 1 also
            # underflows in Nat, so C gets 5 where the model gets 4.
            text = change(text, "(.lit 2)",
                          "(.bin .sub (.lit 4) (.bin .sub (.lit 0) (.lit 1)))")
        return text

    scratch, compile_module = program_mutants(directory, env, edit)
    for module in ("BlockPrograms", "ReaderPrograms", "ReaderTrees", "CSource/Memory/Uleb", "ReaderPrinter",
                   "ChargePrograms", "ChargeTrees", "CSource/Charge/Decode", "CSource/Charge/RoundTrip",
                   "OperandPrograms", "MemoryPrograms", "DequePrograms", "DequeOps", "HashPricing",
                   "Verifier/Programs/Walk"):
        compile_module(module)
    generator = scratch(LEAN / "GenerateC.lean")
    subprocess.run(["lean", "--run", generator], cwd=directory, env=env, check=True)
    # All reimports must now succeed. Only the semantic proofs should fail.
    expect_failure(scratch(LEAN / "RegScript/ZstdSequences.lean"), "sequence_casts", env)
    compile_module("OperandTrees")
    compile_module("CSource/Memory/Site")
    expect_failure(scratch(LEAN / "RegScript/CSource/Value/Cache.lean"), "select_site_source", env)
    compile_module("Verifier/Source/BankScan")
    compile_module("Verifier/Source/PackedWalk")
    compile_module("Verifier/Source/Walk")
    expect_failure(scratch(LEAN / "RegScript/CSource/Walk/Repeat/IR.lean"), "last", env)
    expect_failure(scratch(LEAN / "RegScript/CSourceCharge.lean"), "spanUnits_exact", env,
                   "debit_eq", "repeatDebit_eq")
    expect_failure(scratch(LEAN / "RegScript/Header.lean"), "early_width", env)
    expect_failure(scratch(LEAN / "RegScript/ZstdNativeOutput.lean"), "slotAt_eq", env)
    expect_failure(scratch(LEAN / "RegScript/ReaderBounds.lean"), "pageSlot_safe", env)


def main():
    check_coverage()
    with TemporaryDirectory(prefix="regscript-sources-") as directory:
        root = Path(directory).resolve()
        (root / "lean/Mutant").mkdir(parents=True)
        copyfile(LEAN / "lean-toolchain", root / "lean/lean-toolchain")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(
            [str(root / "lean"), str(LEAN / ".lake/build/lib/lean")]))
        for pattern in ("interpreter/*.h", "interpreter/*.c", "interpreter/generated/alu.inc",
                        "p2mr-program-compression/z16.[ch]"):
            for path in ROOT.glob(pattern):
                target = root / path.relative_to(ROOT)
                target.parent.mkdir(parents=True, exist_ok=True)
                copyfile(path, target)

        check_c(root, env, "CSource/Dispatch/Policy", "interpreter/policy.h",
                ("P_MOVE = 0x15", "P_MOVE = 0x80", "route_eq"),
                # The switch arm survives each swap. Its internal decision must fail.
                ("P_CONST = 0x00, P_ARG = 0x01", "P_CONST = 0x01, P_ARG = 0x00", "Test.label_value"),
                ("P_BOOLAND = 0x08, P_BOOLOR = 0x09",
                 "P_BOOLAND = 0x09, P_BOOLOR = 0x08", "Test.label_value"),
                ("P_VERIFY = 0x13", "P_VERIFY = 0x30", "Test.label_value"))
        # The marker range uses literals in packed_policy. Reimport the
        # edited body here since the release table is already compiled.
        marker = root / "lean/Mutant/PackedMarker.lean"
        marker.write_text("""import RegScript.CSource.Header.Predicates
open RegScript RegScript.CSource RegScript.CSource.Clang
def current := cPrograms! "verify.c" ["packed_policy"]
theorem marker_eq (k : Nat) :
    (HeaderPredicate.decodeMarker current[0].program).get (by rfl) k =
      ReleaseControl.policyMarker k := by rfl
""")
        check_mutations(root, env, marker, "interpreter/verify.c", [
            ("kind >= 0x2c", "kind >= 0x2d", "marker_eq"),
        ])
        # Check the dispatch guards before the marker predicate. Missing a
        # guard can turn an assigned instruction into a SUCCESS marker.
        check_c(root, env, "Verifier/Source/Policy", "interpreter/policy.c",
                ("slot >= 996", "slot >= 995", "packed_alu_source"))
        check_c(root, env, "Verifier/Source/PackedWalk", "interpreter/verify.c",
                ("id >= 16 && id <= 22", "id >= 16 && id < 22", "packed_constant_source"),
                ("kind == 0x32", "kind == 0x31", "packed_policy_source"),
                ("tag < 0x30", "tag <= 0x30", "packed_unary_source"),
                ("op == OP_HASH || op == OP_JOIN", "op == OP_HASH || op == OP_READ", "packed_instruction_source"))
        check_c(root, env, "Extensions/Source", "interpreter/extensions.c",
                ("rs_peek(r) < 0x80", "rs_peek(r) <= 0x80", "stream_join_source"),
                ("field > RS_TX_FEE", "field >= RS_TX_FEE", "extension_source"),
                ("field <= RS_TX_OUTPUT_SCRIPT", "field <= RS_TX_SPENDING_TOTAL", "extension_source"),
                ("fields->framed = code >= 0x80", "fields->framed = code >= 0xc1", "stream_fields_source"))
        check_c(root, env, "Extensions/BankSource", "interpreter/extensions.c",
                ("if (indexed &&", "if (!indexed &&", "txget_source"),
                ("value.len <= RS_VALUE_BYTES && rs_write_value",
                 "value.len <= RS_VALUE_BYTES && debit(m, units(value.len, 8)) && rs_write_value",
                 "txget_source"))
        check_c(root, env, "CSource/Dispatch/Base", "interpreter/internal.h",
                ("OP_JOIN = 6", "OP_JOIN = 16", "route_eq"),
                ("OP_PATH = 7", "OP_PATH = 17", "route_eq"))
        check_c(root, env, "Verifier/Reduction", "interpreter/packed.h",
                ("a < b ? b - a", "a > b ? b - a", "recovered"),
                ("(x >> 1) & 0x55", "(x >> 1) & 0x54", "recovered"),
                ("sum += d * d", "sum += d + d", "recovered"),
                ("memset(repeated, pivot,", "memset(repeated, 0,", "recovered"),
                ("y += step;", "y += 16;", "recovered"),
                ("reduce_hamming(x, &pivot, n, 0)", "reduce_hamming(x, &pivot, n, 1)", "recovered"))
        subprocess.run(["lean", "tests/Entries.lean"], cwd=LEAN, env=env, check=True)
        check_access(root, env)
        check_ignored_read(root, env)
        # Reimport the edited byte helpers rather than reading the cached table.
        reader = root / "lean/Mutant/ProgramReader.lean"
        reader.write_text(change((LEAN / "RegScript/CSource/Walk/ProgramReader.lean").read_text(),
                                 "open Clang.Release (programReader)",
                                 'def programReader := cPrograms! "verify.c" ["rs_peek", "rs_next"]'))
        check_mutations(root, env, reader, "interpreter/internal.h", [
            ("return r->bytes.data[r->pos];", "return r->bytes.data[r->pos++];", "resident"),
            ("return r->bytes.data[r->pos++];", "return r->bytes.data[r->pos];", "resident"),
        ])
        check_c(root, env, "Verifier/Source/Value", "interpreter/values.c",
                ("rs_program_position(m, r, r->pos - 2)", "rs_program_position(m, r, r->pos - 1)", "sighash_source"),
                ("m->cached_flags = 0;", "m->cached_flags = 1;", "sighash_source"),
                ("value.len != 1) return false;", "value.len > 1) return false;", "sighash_source"))
        check_c(root, env, "CSource/HostStatus", "interpreter/host.c",
                ("status != RS_VALID && status != RS_INVALID", "status == RS_HOST_ERROR", "verdict_step"),
                ("if (!success) call->failed", "if (success) call->failed", "completed_step"),
                ("allowance - base", "allowance + base", "input_cost_source"),
                ("call.failed || rs_workspace_error", "call.failed && rs_workspace_error", "finish_eq"))
        check_c(root, env, "Verifier/Source/Batch", "interpreter/pages.c",
                ("r, probe.reader.pos, more", "r, r->pos, more", "page_read_source"),
                ("return RS_SCAN_COMPLETE;", "return RS_SCAN_SUCCESS;", "scan_decoded_source"))
        check_c(root, env, "Verifier/Source/Batch", "interpreter/verify.c",
                ("RsPageReads *pages = m->v->pages;", "RsPageReads *pages = NULL;",
                 "run_deque_main_source"),
                ("scan ? NULL : &age", "scan ? &age : NULL", "batch_argument_source"),
                ("memset(d.ages, 0, cursor_bytes)", "memset(d.ages, 1, cursor_bytes)",
                 "run_deque_program_source"),
                ("id >= d->routine_count", "id > d->routine_count", "batch_visit_source"),
                ("def->body.data >= rs_reader_at(r, 0)", "def->body.data > rs_reader_at(r, 0)", "batch_visit_source"),
                ("0x7fff ^ def->return_mask", "0x7fff & def->return_mask", "batch_visit_source"),
                ("more && id == 255", "more && id == 254", "batch_visit_source"),
                ("d->call_count >= d->routine_count", "d->call_count > d->routine_count",
                 "call_deque_routine_source"))
        check_c(root, env, "Verifier/Source/Batch", "interpreter/scan.h",
                ("code >> 12", "code >> 11", "deque_layout_source"))
        check_c(root, env, "Verifier/Source/Batch", "interpreter/packed.h",
                ("ext < 15", "ext < 14", "rs_directory_ranges_source"),
                ("mask >= 32768", "mask > 32768", "rs_directory_ranges_source"))
        check_c(root, env, "Verifier/Source/Workspace", "interpreter/internal.h",
                ("unsigned resident_slots, cell_width;", "unsigned cell_width, resident_slots;",
                 "workspace_type"))
        check_c(root, env, "CSourceReaderCore", "interpreter/internal.h",
                ("size_t pos; } Reader;", "size_t pos; uint8_t extra; } Reader;", "cursor_type"))
        check_c(root, env, "Deque", "interpreter/memory.c",
                ("index < bank->capacity ?", "index <= bank->capacity ?", "index_source"))
        check_c(root, env, "CSourceBankStorage", "interpreter/memory.c",
                ("deque_index(bank, forward) * bank->stride",
                 "deque_index(bank, forward) * bank->width", "slot_source"))
        check_c(root, env, "BankStorageSource", "interpreter/memory.c",
                ("slot[1] << 8", "slot[1] << 7", "codec_source"),
                ("if (oldest) bank->first = deque_index(bank, 1);",
                 "if (oldest) bank->first = deque_index(bank, 2);", "ring_read"))
        check_c(root, env, "CSourceWrite", "interpreter/memory.c",
                ("m->deques->dirty & (1u << slot)", "m->deques->preserve & (1u << slot)", "cells_source"),
                ("if (len > w->cell_width)", "if (len >= w->cell_width)", "cells_source"),
                ("memmove(data, value.data, value.len)", "memmove(data, value.data, 1)", "cells_source"))
        check_c(root, env, "CSourceMemoryLayout", "interpreter/memory.c",
                ("0x30 && m->in_loop", "0x30 && !m->in_loop", "source_tree"),
                ("rs_byte(r, &selector) && rs_source", "rs_byte(r, &selector) || rs_source", "operand_tree"),
                ("deque_push(m->deques, 0, value, false)",
                 "deque_push(m->deques, 0, value, true)", "write_tree"),
                ("parts[(*used)++] = deque_value", "parts[++(*used)] = deque_value", "segments_tree"),
                ("units(out->len, 8)", "units(out->len, 4)", "read_tree"),
                ("mode == 6 ?", "mode == 7 ?", "bank_selector_tree"))
        check_c(root, env, "BankSource", "interpreter/internal.h",
                ("capacity, first, count;", "capacity, count, first;", "descriptor_types"))
        check_c(root, env, "BankSource", "interpreter/memory.c",
                ("age < target->count", "age <= target->count", "op_tree"))
        check_c(root, env, "CSourceDriver", "interpreter/internal.h",
                ("WALK_MORE } Outcome;", "WALK_MORE = 3 } Outcome;", None))
        check_c(root, env, "CSourceVerifierInput", "interpreter/register_script.h",
                ("RS_MAX_WITNESS = 4000000", "RS_MAX_WITNESS = 4000 * 1000", None))
        check_c(root, env, "Header", "interpreter/memory.c",
                ("byte > 15", "byte >= 15", "uleb_source"),
                ("            *out = value;", "            *out = shift;", "uleb_source"))
        check_c(root, env, "CSourcePolicyRead", "interpreter/memory.c",
                ("payload.data[i] << (8 * i)", "payload.data[i] << (7 * i)", "compact_source"))
        check_c(root, env, "CSourcePolicyRead", "interpreter/verify.c",
                ("len <= r->bytes.len - r->pos && rs_take",
                 "len < r->bytes.len - r->pos && rs_take", "skip_literal_source"))
        check_c(root, env, "Verifier/Source/Stack", "interpreter/memory.c",
                ("previous + delta", "previous - delta", "rs_cursor_source"),
                ("(selector - 1) / 2", "(selector - 1) / 3", "rs_cursor_source"),
                ("d->ages[slot] = live;", "d->ages[slot] = 0;", "rs_cursor_source"))
        guard = "if (page < SLOTS)"
        z16 = "p2mr-program-compression/z16.c"
        check_c(root, env, "ZstdLayout", z16,
                ("LL, OF, ML", "OF, LL, ML", "interface_source"),
                ("uint16_t owner[SLOTS]", "uint16_t owner[SLOTS + 1]", "Output_source"))
        check_c(root, env, "ZstdSequences", z16,
                ("LL_DEFAULT[36] = {\n    4,", "LL_DEFAULT[36] = {\n    3,", "llDefault_source"),
                ("LL_BASE[36] = {", "LL_BASE[37] = {", None),
                ("LL_BITS[36] = {\n    0,", "LL_BITS[36] = {\n    256,", None))
        check_c(root, env, "ZstdNativeOutput", z16,
                ("(bit & 7) > 2", "(bit & 7) > 4", "page_slot_source"),
                (guard, "if (page == SLOTS) return 0;\n    " + guard, "page_slot_source"),
                (guard, "unexpected_label: ;\n    " + guard, None))
        check_c(root, env, "ZstdPrimitives", z16,
                ("31u - (unsigned)", "30u - (unsigned)", "floor_log2_source"),
                ("while (x >>= 1)", "while (x >>= 2)", "portable_floor_log2_source"))
        check_c(root, env, "ZstdNativeFse", z16,
                ("freq[53] = {0}", "freq[53] = {1}", "read_fse_source"))
        check_c(root, env, "CSourceCompute", "interpreter/hash.c",
                ("units(revisits * parts, 8)", "units(revisits * parts, 4)", "declared_chain_source"))
        check_uleb_store(root, env)
        check_rv_images(root / "lean", env)
        check_formals(root / "lean", env)
        check_public_entry(root / "lean", env)
        check_programs(root / "lean", env)
    print("Rejected changed C trees and RV64 images, incorrect reader bounds and unchecked subtraction.")


if __name__ == "__main__":
    main()
