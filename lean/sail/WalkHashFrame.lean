import WalkSpecial

/-! Scanning HASH only needs the selector count. The release frame
  includes the field bytes as well as the skipped selectors. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Hash

open ReleaseHashFields

def selectors (bs : List UInt8) : Option Wire.Frame := do
  let ((_, count), tail) ← read byte bs
  Wire.fixed count tail

variable {domain : Nat → Prop} {v : Registers} {pc p len : Nat} {m : RAM}
  {s : Cpu} {text : List Nat} {bs : List UInt8}

theorem selectors_frame (done : OperandStep text domain s v pc p len m (selectors bs)) :
    OperandStep text domain s v pc p len m (frame bs) := by
  unfold selectors at done
  unfold frame
  cases eq : read byte bs with
  | none => rw [eq] at done; exact done
  | some data =>
    obtain ⟨⟨width,count⟩,tail⟩ := data
    rw [eq] at done
    simp only [bind, Option.bind_some, fixed_span] at done ⊢
    obtain ⟨fits, rest⟩ := ReleaseHashFields.consumed eq
    rw [rest, List.length_drop, List.drop_drop] at done
    by_cases enough : headerSize count + count ≤ bs.length
    · rw [if_pos (by omega)] at done
      rw [if_pos enough]
      exact done
    rw [if_neg (by omega)] at done
    rw [if_neg enough]
    exact done

def extended : List UInt8 → Option Wire.Frame
  | [] => none
  | count :: tail =>
    if count.toNat = 0 ∨ 7 < count.toNat then Wire.fixed count.toNat tail else none

theorem selectors_cons (b : UInt8) (tail : List UInt8) :
    selectors (b::tail) =
      if 32 ≤ b.toNat then Wire.fixed (b.toNat / 32) tail else extended tail := by
  unfold selectors
  split
  · rename_i small
    rw [ReleaseHashFields.inline _ _ small]
    rfl
  rename_i long
  cases tail with
  | nil =>
    have eq := (Prod.mk.inj (split_eq b)).2
    simp [ReleaseHashFields.read, bind, StateT.bind, byte, eq,
      Nat.div_eq_of_lt (by omega : b.toNat < 32), extended]
  | cons count rest =>
    rw [ReleaseHashFields.extended _ _ _ (by omega), extended]
    split <;> rfl

end Hash

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
