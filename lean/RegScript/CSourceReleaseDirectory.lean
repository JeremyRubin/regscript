import RegScript.CSource.Directory.Control
import RegScript.CSource.Directory.Definitions
import RegScript.CSource.Directory.BankTable
import RegScript.CSource.Directory.Reader

namespace RegScript.ReleaseDirectory

open RestrictedC.Verifier.Batch (directory)
open CSource

/-- The fixed arrays in the generated declarations match the limits
used by the packed directory header and routine range table. -/
theorem directory_bounds :
    directory.banks = cEnumValue! "RS_DEQUE_BANKS" ∧
    directory.routines = cEnumValue! "MAX_ROUTINES" := ⟨rfl, rfl⟩

/-- Layout, definitions and the final main span share a single reader.
A false result discards partial directory stores. -/
def nativeAdmit (scan : Bytes → Option α) (budget : Nat) (program : Bytes) : Option (Scanned α) := do
  let r := (Reader.start program).skip DequeControl.plan.start
  let (h,r) ← DequeHeader.atCursor DequeHeader.plan program r
  guard (h.banks + h.routines ≤ budget)
  let (banks,used,r) ← readBanks program h.banks DequeBanks.plan.initialBytes r
  let (routines,summaries,main,starts) ← definitions scan program h.routines r
  return ⟨⟨h,banks,used,routines,main,starts⟩,summaries,budget - (h.banks + h.routines)⟩

private theorem project (scan : Bytes → Option α) (budget : Nat) (program : Bytes) :
    nativeAdmit scan budget program = (do
      let (h,wire) ← Compute.readHeader (program.map UInt8.toFin)
      guard (h.banks + h.routines ≤ budget)
      let (banks,used,wire) ← bankTable Header.readU32 place h.banks 0 wire
      let (ns,body) ← lengths Header.readU32 h.routines wire
      let (routines,main) ← splitBodies ns body
      let summaries ← routines.mapM scan
      return ⟨⟨h,banks,used,routines,main,positions (program.length-body.length) ns⟩,summaries,budget - (h.banks + h.routines)⟩) := by
  rw [nativeAdmit,DequeControl.start_eq,← Reader.start_wire program]
  apply DequeHeader.bind_eq (Reader.start_live program)
  intro h r live same
  dsimp only
  by_cases enough : h.banks + h.routines ≤ budget
  · simp only [guard,enough,↓reduceIte,pure,bind,Option.bind_some]
    apply banks_bind live h.banks 0 (by decide)
    intro bs used next valid span
    dsimp only
    simp only [definitions_eq scan h.routines valid (span.trans same),bind,Option.bind_assoc,
      pure,Option.bind_some]
  · simp [guard,enough,failure]

theorem native_admit_eq (scan : Bytes → Option α) (budget : Nat) (program : Bytes) :
    nativeAdmit scan budget program = admit scan budget program := by
  rw [project]
  unfold admit parse layout
  simp only [List.length_map]
  simp only [bind, Option.bind_assoc]
  cases h : Compute.readHeader (program.map UInt8.toFin) with
  | none => rfl
  | some pair =>
    obtain ⟨header, tail⟩ := pair
    simp only [Option.bind_some]
    by_cases enough : header.banks + header.routines ≤ budget
    · simp [guard,enough]
    · simp [guard,enough,failure]

end RegScript.ReleaseDirectory
