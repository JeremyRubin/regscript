import RegScript.CSource.Directory.Control
import RegScript.CSource.Directory.Definitions
import RegScript.CSource.Directory.BankTable
import RegScript.CSource.Directory.Reader

namespace RegScript.ReleaseDirectory

open RestrictedC.Verifier.Batch (directory)
open CSource

/-- The fixed arrays in the generated declarations match the limits
used by the count checks in read_deque_header and deque_definitions. -/
theorem directory_bounds :
    directory.banks = cEnumValue! "RS_DEQUE_BANKS" ∧
    directory.routines = cEnumValue! "MAX_ROUTINES" := ⟨rfl, rfl⟩

/-- Layout, definitions and the final main span share a single reader.
A false result discards partial directory stores. -/
def nativeAdmit (scan : Bytes → Option α) (budget : Nat) (program : Bytes) : Option (Scanned α) := do
  let r := (Reader.start program).skip DequeControl.plan.start
  let (h,r) ← DequeHeader.atCursor DequeHeader.plan program r
  guard (h.banks ≤ budget)
  let (banks,used,r) ← readBanks program h.banks DequeBanks.plan.initialBytes r
  let (n,r) ← Reader.word? program r
  guard (n ≤ DequeRoutines.plan.limit ∧ n ≤ budget - h.banks)
  let (routines,summaries,main,starts) ← definitions scan program n r
  return ⟨⟨h,banks,used,routines,main,starts⟩,summaries,budget - h.banks - n⟩

private theorem project (scan : Bytes → Option α) (budget : Nat) (program : Bytes) :
    nativeAdmit scan budget program = (do
      let (h,wire) ← Compute.readHeader (program.map UInt8.toFin)
      guard (h.banks ≤ budget)
      let (banks,used,wire) ← bankTable Header.readU32 place h.banks 0 wire
      let (n,wire) ← Header.readU32 wire
      guard (n ≤ DequeRoutines.plan.limit ∧ n ≤ budget - h.banks)
      let (ns,body) ← lengths Header.readU32 n wire
      let (routines,main) ← splitBodies ns body
      let summaries ← routines.mapM scan
      return ⟨⟨h,banks,used,routines,main,positions (program.length-body.length) ns⟩,summaries,budget - h.banks - n⟩) := by
  rw [nativeAdmit,DequeControl.start_eq,← Reader.start_wire program]
  apply DequeHeader.bind_eq (Reader.start_live program)
  intro h r live same
  dsimp only
  by_cases enough : h.banks ≤ budget
  · simp only [guard,enough,↓reduceIte,pure,bind,Option.bind_some]
    apply banks_bind live h.banks 0 (by decide)
    intro bs used next valid span
    dsimp only
    apply Reader.word_bind valid
    intro n last final stays
    simp only [definitions_eq scan n final (stays.trans (span.trans same)),bind,Option.bind_assoc,
      pure,Option.bind_some]
  · simp [guard,enough,failure]

set_option linter.unusedSimpArgs false in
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
    simp only [bind, Option.bind_some]
    cases b : bankTable Header.readU32 place header.banks 0 tail with
    | none => by_cases enough : header.banks ≤ budget <;> simp [guard, enough, failure]
    | some triple =>
      obtain ⟨banks, used, rest⟩ := triple
      cases r : Header.readU32 rest with
      | none => by_cases enough : header.banks ≤ budget <;> simp [guard, enough, failure, r]
      | some pair =>
        obtain ⟨n, wire⟩ := pair
        have limit := CSource.DequeRoutines.limit_eq
        cases l : lengths Header.readU32 n wire with
        | none =>
          by_cases a : header.banks ≤ budget <;> by_cases w : n ≤ 255 <;>
            by_cases c : n ≤ budget - header.banks <;> simp [guard, *, failure, bind]
        | some pair =>
          obtain ⟨sizes, body⟩ := pair
          cases sp : splitBodies sizes body with
          | none =>
            by_cases a : header.banks ≤ budget <;> by_cases w : n ≤ 255 <;>
              by_cases c : n ≤ budget - header.banks <;>
              simp [guard, *, failure, bind]
          | some pair =>
            obtain ⟨routines, main⟩ := pair
            cases sm : routines.mapM scan <;>
              by_cases a : header.banks ≤ budget <;> by_cases w : n ≤ 255 <;>
              by_cases c : n ≤ budget - header.banks <;>
              first
              | (have total : header.banks+n ≤ budget := by omega
                 simp [guard, *, failure, Nat.sub_sub, bind])
              | (have total : ¬ header.banks+n ≤ budget := by omega
                 simp [guard, *, failure, Nat.sub_sub, bind])

end RegScript.ReleaseDirectory
