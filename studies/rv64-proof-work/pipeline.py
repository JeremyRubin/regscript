"""Replay untrusted DWARF and relocation hints against the linked verifier."""

from argparse import ArgumentParser
import os
from pathlib import Path
import re
from struct import unpack_from
from subprocess import run
from tempfile import TemporaryDirectory

from hints import ROOT, debug_link, relocations, symbolize
from sail.check import block_checks

HERE = Path(__file__).resolve().parent
LEAN = ROOT / "lean"


def propose(work, reorder):
    elf, base, size = debug_link(work, "-gline-tables-only", reorder=reorder)
    sites = symbolize(elf, base, size)
    image = (work / "verifier.bin").read_bytes()

    def index(addr):
        delta = addr - base
        if delta < 0 or delta % 4:
            raise ValueError("unaligned or negative word offset")
        return delta // 4

    calls = []
    readers = []
    reloc = sorted(relocations(elf))
    for addr, fields in reloc:
        if fields[0] != "R_RISCV_CALL_PLT":
            continue
        if fields[-2:] != ["+", "0"]:
            raise ValueError("unexpected call addend")
        pc, dest = index(addr), index(int(fields[1], 16))
        first, second = unpack_from("<II", image, 4 * pc)
        hi = (first & 0xfffff000) - ((first >> 31) << 32)
        lo = (second >> 20) - ((second >> 31) << 12)
        tail = "true" if (second >> 7) & 31 == 0 else "false"
        calls.append(f"⟨{pc}, {dest}, {tail}, {hi % 2**64}, {lo % 2**64}⟩")
        if fields[2] == "rs_byte" and [f["FunctionName"] for f in sites[pc]] == ["batch_visit"]:
            readers.append((pc, dest))

    (site, reader), = readers
    if reorder and reader >= site:
        raise ValueError("relink did not move rs_byte before its caller")
    failure, = [index(int(fields[1], 16)) for addr, fields in reloc
                if addr == base + 4*(site+2) and fields[0] == "R_RISCV_BRANCH"]
    if site < 2:
        raise ValueError("missing batch arguments")
    print(f"{len(calls)} transfers, batch setup {site-2}, reader {reader}, reject {failure}",
          flush=True)
    # Only integer and Boolean hints enter Lean.
    return ("import ReplayCode\nnamespace RegScript.RV64.Replay\n" +
            f"def site : BatchId.Site := ⟨{site-2}, {reader}, {failure}⟩\n" +
            "def proposed : List Transfer := [\n  " + ",\n  ".join(calls) +
            "]\nend RegScript.RV64.Replay\n")


def compile_module(work, name, src=None, *, library=None):
    path = work / (name.replace(".", "/") + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    if src is None:
        src = (HERE / path.name).read_text()
    path.write_text(src)
    search = [str(work)] if library is None else [str(work), str(library)]
    run(["lean", "-j2", "-DwarningAsError=true", "--tstack=400000", f"--root={work}",
         "-o", path.with_suffix(".olean"), path], cwd=LEAN,
        env={**os.environ, "LEAN_PATH": os.pathsep.join(search)}, check=True)


def replay(work, reorder, sail=None):
    data = propose(work, reorder)
    if sail is None:
        for module in ("RV64", "RVLinked", "RVLeaves", "RV.Segment", "RV.Transfer",
                       "RV.BatchId", "RV.Verifier.Image", "RV.Verifier.Code"):
            source = LEAN / "RegScript" / (module.replace(".", "/") + ".lean")
            compile_module(work, "RegScript." + module, source.read_text())
    else:
        # A prebuilt Sail module might refer to an older verifier. Compare
        # its imported declarations with the freshly checked release image.
        release = (LEAN / "RegScript/RV/Verifier/Image.lean").read_text()
        names = re.findall(r"^def (\w+) :", release, re.M)
        namespace = "RegScript.RV64.Verifier"
        match = ("import RegScript.RV.Verifier.Image\n" + release.replace(namespace, "Snapshot") +
                 "".join(f"example : {namespace}.{n} = Snapshot.{n} := rfl\n" for n in names))
        compile_module(work, "CheckImage", match, library=sail)
    source = "Verifier"
    imports = "import RegScript.RV.BatchId\nimport RegScript.RV.Verifier.Code\n"
    if reorder:
        image = (work / "Relink.lean").read_text()
        source = "Reordered"
        compile_module(work, source, image.replace("RegScript.RV64.Verifier", "RegScript.RV64.Reordered"),
                       library=sail)
        imports += "import Reordered\n"
    code = (imports + "namespace RegScript.RV64.Replay\n" +
            f"def words := {source}.blocks.flatten\n"
            f"def dataAddress := {source}.dataAddress\n"
            f"def rodata := {source}.rodata\n"
            "def text := words.flatMap Verifier.little\n"
            "def code := loadLinked text 0\n"
            "abbrev segment := runSegment code\n"
            "end RegScript.RV64.Replay\n")
    compile_module(work, "ReplayCode", code, library=sail)
    compile_module(work, "Proposed", data, library=sail)
    compile_module(work, "Checked", library=sail)
    print("Checked direct transfers and the ID decision", flush=True)
    if sail is not None:
        proof = "verifier_image"
        checks = ""
        if reorder:
            print("Checking all reordered instruction words against Sail", flush=True)
            checks = ("namespace Alternate\nopen Reordered\n" + block_checks(image, release) +
                      "end Alternate\n")
            proof = ("(show WordsChecked 0 Replay.words from Alternate.checked.flatten).image "
                     "(by rw [Replay.words, List.length_flatten]; decide +kernel)")
        witness = ("import ReplayCode\nimport VerifierFetch\nnamespace RegScript.RV64.SailProof\n" +
                   checks + "set_option maxRecDepth 65536\n"
                   f"theorem replay_image : Link.Image Replay.text := {proof}\n"
                   "run_cmd auditExecution (allowPlatform := true)\n"
                   "end RegScript.RV64.SailProof\n")
        compile_module(work, "ReplayImage", witness, library=sail)
        compile_module(work, "SailCall", library=sail)
        compile_module(work, "SailTruth", library=sail)
        compile_module(work, "SailExec", library=sail)
        print("Checked transfers, batch ID dispatch and reserved main execution through Sail", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--relink", action="store_true", help="also replay with the reader and caller moved")
    parser.add_argument("--sail-dir", type=Path, help="also use a matching lean/sail/check.py build")
    args = parser.parse_args()
    sail = args.sail_dir.resolve() if args.sail_dir else None
    with TemporaryDirectory() as temp:
        replay(Path(temp), False, sail)
    if args.relink:
        with TemporaryDirectory() as temp:
            replay(Path(temp), True, sail)


if __name__ == "__main__":
    main()
