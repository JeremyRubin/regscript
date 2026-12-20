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

private def cRead : Read := Header.nativeU32
private theorem cRead_eq : cRead = Header.readU32 := funext Header.read_u32_eq

/-- Interpret the bank and routine loops of the generated declarations.
Arithmetic uses their checked ranges. A false result discards partial writes;
directory storage, body spans and the workspace are disjoint and backed. -/
def nativeAdmit (scan : Bytes → Option α) (budget : Nat) (program : Bytes) : Option (Scanned α) := do
  let (h, wire) ← DequeHeader.read (program.drop DequeControl.plan.start)
  guard (h.banks ≤ budget)
  let (banks, used, wire) ← bankTable cRead DequeBanks.make h.banks DequeBanks.plan.initialBytes wire
  let (n, wire) ← cRead wire
  guard (n ≤ CSource.DequeRoutines.plan.limit ∧ n ≤ budget - h.banks)
  let (routines, summaries, main) ← definitions cRead scan n wire
  return ⟨⟨h, banks, used, routines, main⟩, summaries, budget - h.banks - n⟩

set_option linter.unusedSimpArgs false in
theorem native_admit_eq (scan : Bytes → Option α) (budget : Nat) (program : Bytes) :
    nativeAdmit scan budget program = admit scan budget program := by
  unfold nativeAdmit admit parse layout
  rw [DequeControl.start_eq, List.drop_zero]
  simp only [DequeHeader.read_eq, cRead_eq, definitions_eq, show DequeBanks.plan.initialBytes = 0 from rfl,
    bind, Option.bind_assoc]
  cases h : Compute.readHeader (program.map UInt8.toFin) with
  | none => rfl
  | some pair =>
    obtain ⟨header, tail⟩ := pair
    simp only [bind, Option.bind_some, banks_eq _ _ _ (by decide : 0 ≤ 520000)]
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
              simp [guard, *, failure, bind, bodies_eq]
          | some pair =>
            obtain ⟨routines, main⟩ := pair
            cases sm : routines.mapM scan <;>
              by_cases a : header.banks ≤ budget <;> by_cases w : n ≤ 255 <;>
              by_cases c : n ≤ budget - header.banks <;>
              first
              | (have total : header.banks+n ≤ budget := by omega
                 simp [guard, *, failure, bodies_eq, Nat.sub_sub, bind])
              | (have total : ¬ header.banks+n ≤ budget := by omega
                 simp [guard, *, failure, bodies_eq, Nat.sub_sub, bind])

end RegScript.ReleaseDirectory
