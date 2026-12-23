import RegScript.CSource.Batch.Peak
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

/-- The directory assigns cursor slots in descriptor order. A rejected
prefix leaves no accessible directory. -/
def cursorSlots : List Bank → Nat → Option Nat
  | [], n => some n
  | b::bs, n => do
    let next ← BatchPeak.update n b.cursorCount
    cursorSlots bs next

theorem cursorSlots_eq (bs : List Bank) (n : Nat) (valid : n ≤ 255) :
    cursorSlots bs n = if n + (bs.map Bank.cursorCount).sum ≤ 255
      then some (n + (bs.map Bank.cursorCount).sum) else none := by
  induction bs generalizing n with
  | nil => simp [cursorSlots,valid]
  | cons b bs ih =>
    rw [cursorSlots,BatchPeak.update_eq _ _ valid]
    simp only [List.map_cons,List.sum_cons,← Nat.add_assoc]
    split
    · rename_i ok
      exact ih _ ok
    · split <;> first | rfl | omega

/-- Layout, definitions and the final main span share a single reader.
A false result discards partial directory stores. -/
def nativeAdmit (scan : Bytes → Option α) (budget : Nat) (program : Bytes) : Option (Scanned α) := do
  let r := (Reader.start program).skip DequeControl.plan.start
  let (h,r) ← DequeHeader.atCursor DequeHeader.plan program r
  guard (h.banks + h.routines ≤ budget)
  let (banks,used,r) ← readBanks program h.banks DequeBanks.plan.initialBytes r
  let n ← cursorSlots banks 0
  guard (used + 4*n ≤ 520000)
  let cost := h.banks + h.routines + (4*n+7)/8
  guard (cost ≤ budget)
  let (routines,summaries,main,starts) ← definitions scan program h.routines r
  return ⟨⟨h,banks,used,routines,main,starts⟩,summaries,budget - cost⟩

private theorem project (scan : Bytes → Option α) (budget : Nat) (program : Bytes) :
    nativeAdmit scan budget program = (do
      let (h,wire) ← Compute.readHeader (program.map UInt8.toFin)
      guard (h.banks + h.routines ≤ budget)
      let (banks,used,wire) ← bankTable Header.readU32 place h.banks 0 wire
      let n := (banks.map Bank.cursorCount).sum
      guard (n ≤ 255 ∧ used + 4*n ≤ 520000)
      let cost := h.banks + h.routines + (4*n+7)/8
      guard (cost ≤ budget)
      let (ns,body) ← lengths Header.readU32 h.routines wire
      let (routines,main) ← splitBodies ns body
      let summaries ← routines.mapM scan
      return ⟨⟨h,banks,used,routines,main,positions (program.length-body.length) ns⟩,summaries,budget - cost⟩) := by
  rw [nativeAdmit,DequeControl.start_eq,← Reader.start_wire program]
  apply DequeHeader.bind_eq (Reader.start_live program)
  intro h r live same
  dsimp only
  by_cases enough : h.banks + h.routines ≤ budget
  · simp only [guard,enough,↓reduceIte,pure,bind,Option.bind_some]
    apply banks_bind live h.banks 0 (by decide)
    intro bs used next valid span
    dsimp only
    rw [cursorSlots_eq _ _ (by decide), Nat.zero_add]
    by_cases bound : (bs.map Bank.cursorCount).sum ≤ 255
    · simp only [bound,↓reduceIte,true_and,definitions_eq scan h.routines valid (span.trans same),
        bind,Option.bind_assoc,pure,Option.bind_some]
    · simp [bound,failure]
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
    cases bankTable Header.readU32 place header.banks 0 tail with
    | none => simp [guard]
    | some result =>
      obtain ⟨bs,used,wire⟩ := result
      by_cases enough : header.banks + header.routines ≤ budget
      · by_cases full : header.banks + header.routines + (4*(bs.map Bank.cursorCount).sum+7)/8 ≤ budget
        · simp [guard,enough,full]
        · simp [guard,enough,full,failure]
      · have full : ¬header.banks + header.routines + (4*(bs.map Bank.cursorCount).sum+7)/8 ≤ budget := by omega
        simp [guard,enough,full,failure]

end RegScript.ReleaseDirectory
