import RegScript.CSource.Directory.Definitions
import RegScript.BankPlan
import RegScript.BatchPrograms
import RegScript.CSource.Directory.Reader

namespace RegScript.ReleaseDirectory

open RestrictedC.Verifier.Batch (directory DirectoryRules InitialCount)

/-- The fixed arrays in the generated declarations match the limits
used by the count checks in read_deque_header and deque_definitions. -/
theorem directory_bounds :
    directory.banks = cEnumValue! "RS_DEQUE_BANKS" ∧
    directory.routines = cEnumValue! "MAX_ROUTINES" := ⟨rfl, rfl⟩

private def cMax := cEnumValue! "RS_DEQUE_BYTES"
private def cWidth := cEnumValue! "RS_VALUE_BYTES"

private def nativeBank (used code cap : Nat) (array : Bool) : Option Bank := do
  let (width, stride, count) ← directory.bank cMax cWidth used code cap array
  return ⟨used, cap, width + (if count ≠ 0 then 1024 else 0), stride⟩

private def nativePlace (used code cap : Nat) := nativeBank used
  (if code≥cEnumValue! "RS_ARRAY_FLAG" then code-cEnumValue! "RS_ARRAY_FLAG" else code) cap (code≥cEnumValue! "RS_ARRAY_FLAG")

/-- The C division guard checks the product before multiplying it. An
accepted prefix keeps every intermediate offset and product below 2³². -/
private theorem nativeBank_eq (used code cap : Nat) (array : Bool) (hu : used ≤ 520000) :
    nativeBank used code cap array = placeBank used code cap array := by
  have input : (code ≠ 0 ∧ code ≤ 2*cWidth ∧ cap ≠ 0) ↔
      (0 < code ∧ code ≤ 1040 ∧ 0 < cap) := by change (_ ∧ code ≤ 1040 ∧ _) ↔ _; omega
  unfold nativeBank placeBank
  simp only [DirectoryRules.bank, show directory.widthRanges = 2 from rfl, input]
  by_cases valid : 0 < code ∧ code ≤ 1040 ∧ 0 < cap
  · by_cases fixed : code ≤ 520
    · have neg : ¬ code > 520 := by omega
      have bound : cap ≤ (520000-used)/code ↔ used + cap*code ≤ 520000 := by
        rw [Nat.le_div_iff_mul_le valid.1]; omega
      cases array <;> simp [guard, valid, cWidth, cMax, fixed, neg, bound, directory,
        InitialCount.value, Option.bind_assoc, Nat.ne_of_gt valid.2.2]
    · have var : code > 520 := by omega
      have bound : cap ≤ (520000-used)/(code-520+2) ↔ used + cap*(code-520+2) ≤ 520000 := by
        rw [Nat.le_div_iff_mul_le (by omega)]; omega
      cases array <;> simp [guard, valid, cWidth, cMax, fixed, var, bound, directory,
        InitialCount.value, Option.bind_assoc, Nat.ne_of_gt valid.2.2]
  · simp [guard, valid, failure]

theorem place_eq (used code cap : Nat) (hu : used ≤ 520000) :
    nativePlace used code cap = place used code cap :=
  nativeBank_eq _ _ _ _ hu

private theorem bank_step_bound {used code cap : Nat} {b : Bank} (ok : place used code cap = some b) :
    used + cap*b.stride ≤ 520000 := by
  obtain ⟨off,capacity,admitted,_⟩ := place_ok ok
  simpa [Bank.endOffset,off,capacity,Nat.mul_comm] using admitted.2.2.2.2

private def cRead : Read := Header.nativeU32
private theorem cRead_eq : cRead = Header.readU32 := funext Header.read_u32_eq

private theorem banks_eq (count used : Nat) (wire : Wire) (hu : used ≤ 520000) :
    bankTable Header.readU32 nativePlace count used wire = bankTable Header.readU32 place count used wire := by
  induction count generalizing used wire with
  | zero => rfl
  | succ count ih =>
    unfold bankTable
    cases code : Header.readU32 wire with
    | none => rfl
    | some pair =>
      obtain ⟨n, rest⟩ := pair
      cases cap : Header.readU32 rest with
      | none => simp [cap]
      | some pair =>
        obtain ⟨c, tail⟩ := pair
        simp only [bind, Option.bind_some, cap, place_eq used n c hu]
        cases shape : place used n c with
        | none => rfl
        | some b =>
          simp only [Option.bind_some]
          rw [ih _ _ (bank_step_bound shape)]

/-- Interpret the bank and routine loops of the generated declarations.
Arithmetic uses their checked ranges. A false result discards partial writes;
directory storage, body spans and the workspace are disjoint and backed. -/
def nativeAdmit (scan : Bytes → Option α) (budget : Nat) (program : Bytes) : Option (Scanned α) := do
  let (h, wire) ← CSource.DequeHeader.read program
  guard (h.banks ≤ budget)
  let (banks, used, wire) ← bankTable cRead nativePlace h.banks directory.initialBytes wire
  let (n, wire) ← cRead wire
  guard (n ≤ CSource.DequeRoutines.plan.limit ∧ n ≤ budget - h.banks)
  let (routines, summaries, main) ← definitions cRead scan n wire
  return ⟨⟨h, banks, used, routines, main⟩, summaries, budget - h.banks - n⟩

set_option linter.unusedSimpArgs false in
theorem native_admit_eq (scan : Bytes → Option α) (budget : Nat) (program : Bytes) :
    nativeAdmit scan budget program = admit scan budget program := by
  unfold nativeAdmit admit parse layout
  simp only [CSource.DequeHeader.read_eq, cRead_eq, definitions_eq, show directory.initialBytes = 0 from rfl,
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
