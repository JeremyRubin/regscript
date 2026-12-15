import RegScript.NanoBase
import RegScript.ReleaseBatch

namespace RegScript.NanoBase.Uleb

/-- Bit 7 records continuation. Masking it leaves the seven payload bits
in place. Bit 8 preserves continuation across the destructive mask. -/
def digit : Body 9 :=
  .branch 7 (.seq (.literal 8 true) (.literal 7 false)) (.literal 8 false)

private def input (b : UInt8) : Frame 9 := fun i => b.toBitVec.getLsbD i.val

private def payload (s : Frame 9) : Nat :=
  (List.finRange 8).foldr (fun i high => (s ⟨i.val, by omega⟩).toNat + 2*high) 0

def decode (b : UInt8) : Option (Bool × Nat) :=
  (run digit (input b)).map fun s => (s 8, payload s)

private theorem decode_eq (b : UInt8) :
    decode b = some (decide (128 ≤ b.toNat), b.toNat % 128) := by
  have all : ∀ i : Fin 256, decode i.val.toUInt8 =
      some (decide (128 ≤ i.val), i.val % 128) := by decide +kernel
  simpa using all b.toFin

def readDigits : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, _ | _, [] => none
  | fuel+1, b::bs => do
    let (more, low) ← decode b
    if !more then return (low, bs)
    let (high, rest) ← readDigits fuel bs
    guard (high > 0)
    return (low + 128*high, rest)

private theorem digits_eq (fuel : Nat) (bs : List UInt8) :
    readDigits fuel bs = ReleaseBatch.readDigits fuel bs := by
  induction fuel generalizing bs with
  | zero => rfl
  | succ fuel ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have bound := b.toNat_lt
      by_cases h : b.toNat < 128
      · simp [readDigits, ReleaseBatch.readDigits, decode_eq, h, Nat.not_le_of_gt h,
          Nat.mod_eq_of_lt h]
      · have lo : b.toNat % 128 = b.toNat - 128 := by omega
        simp [readDigits, ReleaseBatch.readDigits, decode_eq, h, Nat.le_of_not_gt h, ih, lo]

def u32 (bs : List UInt8) := (readDigits 5 bs).filter (fun (n, _) => n < 2^32)

theorem u32_eq : u32 = ReleaseBatch.u32 := by
  funext bs
  simp [u32, ReleaseBatch.u32, digits_eq]

end RegScript.NanoBase.Uleb
