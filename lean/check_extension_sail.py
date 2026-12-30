"""Check instruction fetch and execution simulation for the extension link."""
from argparse import ArgumentParser
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_rv64 import LEAN, STRING_H, STDLIB_H, verifier_source
from sail.check import block_checks


def check(work, library):
    (work / "string.h").write_text(STRING_H)
    (work / "stdlib.h").write_text(STDLIB_H)
    image = verifier_source(work, extensions=True)
    reference = (LEAN / "RegScript/RV/Verifier/Image.lean").read_text()
    # The proof generator only reuses base blocks after checking equality
    # of both the word index and instruction list inside Lean.
    source = "import VerifierFetch\n" + image.replace("RV64.Verifier", "RV64.SailProof.Extended")
    source += "namespace RegScript.RV64.SailProof.Extended\n"
    source += block_checks(image, reference)
    source += """
def words := blocks.flatten
def text := words.flatMap Verifier.little
def code := loadLinked text 0

theorem image : Link.Image text :=
  (show WordsChecked 0 words from checked.flatten).image
    (by rw [words, List.length_flatten]; decide +kernel)

noncomputable section
open LeanRV64D.Defs LeanRV64D.Functions

theorem runs {s : Cpu} {r : Registers} {m : RAM} {domain : Nat → Prop}
    {pc fuel : Nat} {exit : Link.Exit}
    (entry : Ready s r (ptr pc)) (ram : Covers s m domain)
    (backed : Link.Backed domain (execute rv code fuel pc r) m)
    (finish : (execute rv code fuel pc r).drive m = (.tail exit.target exit.regs, exit.ram)) :
    Link.Simulates text fuel s domain exit :=
  Link.simulate (text := text) image.fetch Link.instruction_sound
    image.fits entry ram ⟨backed, finish⟩

end
run_cmd auditExecution (allowPlatform := true)
end RegScript.RV64.SailProof.Extended
"""
    path = work / "ExtensionImage.lean"
    path.write_text(source)
    print("Checking extended RV64 link against Sail", flush=True)
    subprocess.run(["lean", "-j1", "--tstack=400000", "-DwarningAsError=true",
                    "-DElab.async=false", f"--root={work}", path], cwd=LEAN, check=True,
                   env={**os.environ, "LEAN_PATH": str(library)})


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sail_dir", type=Path, help="output directory of sail/check.py")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        check(Path(tmp), args.sail_dir.resolve())
