import WalkExecAllPairModel

/-! A join rejects an oversized input, an overlapping low word or
  a value which does not fit the requested output width. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open VM

def uintOutput (value width : Nat) : Option Bytes :=
  if 1 ≤ width ∧ width ≤ 8 ∧ value < 256^width then some (bigEndian value width) else none

def joinBitsOutput (xs ys : Bytes) (shift width : Nat) : Option Bytes := do
  guard (xs.length ≤ 8 ∧ ys.length ≤ 8)
  guard (shift ≤ 64 ∧ unsigned ys < 2^shift)
  uintOutput (unsigned xs * 2^shift + unsigned ys) width

def joinBitsResult (ord : Option Nat) (b l r shift width : UInt8) (st : State) :=
  (SourceOp.value st.registers st.banks ord l).bind fun xs =>
    (SourceOp.value st.registers st.banks ord r).bind fun ys =>
      (joinBitsOutput xs ys shift.toNat width.toNat).bind (writeValue st b)

structure JoinBitsEffects (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (pos : Nat) (b l r shift : UInt8) (st : State),
    b.toNat/16 = 4 → st.code = [] →
    effects.ordinary ords pos b [l,r,shift] st =
      joinBitsResult ords.head? b (l%128) (r%128) (shift%128)
        (1 + l/128 + 2*(r/128) + 4*(shift/128)) st

theorem joinBitsOutput.split (xs ys : Bytes) (shift width : Nat) :
    joinBitsOutput xs ys shift width =
      if 8 < xs.length ∨ 8 < ys.length ∨ 64 < shift then none
      else if unsigned ys < 2^shift ∧ unsigned xs * 2^shift + unsigned ys < 2^64 then
        uintOutput (unsigned xs * 2^shift + unsigned ys) width
      else none := by
  by_cases big : 8 < xs.length ∨ 8 < ys.length ∨ 64 < shift
  · rw [if_pos big]
    rcases big with h | h | h <;>
      simp [joinBitsOutput, Nat.not_le_of_lt h, guard, failure, bind]
  rw [if_neg big]
  have small : xs.length ≤ 8 ∧ ys.length ≤ 8 := by omega
  have low : shift ≤ 64 := by omega
  simp only [joinBitsOutput, small, low, guard, true_and, ↓reduceIte, bind, pure, Option.bind_some]
  by_cases fits : unsigned ys < 2^shift
  · simp only [fits, ↓reduceIte, true_and, Option.bind_some]
    split
    · rfl
    rename_i overflow
    unfold uintOutput
    split
    · rename_i h
      have := Nat.pow_le_pow_right (n := 256) (by decide) h.2.1
      omega
    rfl
  simp [fits, failure, Option.bind]

theorem JoinBitsEffects.store (ord : Option Nat) (b l r shift width : UInt8) (st : State)
    (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let xs ← ReleaseWords.operand (ReleaseMachine.effects ord)
        let ys ← ReleaseWords.operand (ReleaseMachine.effects ord)
        let off ← ReleaseMachine.codeByte
        let size ← ReleaseMachine.codeByte
        let out ← liftM (joinBitsOutput xs ys off.toNat size.toNat)
        ReleaseMachine.write (b.toNat % 16) out :
          ReleaseMachine.Op Unit) {st with code := [l,r,shift,width]}
      guard u.code.isEmpty
      return u) =
      joinBitsResult ord b l r shift width st := by
  have lifted (v : Option Bytes) (s : State) :
      (liftM v : ReleaseMachine.Op Bytes) s = v.map (fun xs => (xs,s)) := by
    cases v <;> rfl
  simp only [joinBitsResult, bind, StateT.bind, readSelector]
  cases SourceOp.value st.registers st.banks ord l with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.bind_some, readSelector]
    cases SourceOp.value st.registers st.banks ord r with
    | none => rfl
    | some ys =>
      simp only [Option.map_some, Option.bind_some, ReleaseMachine.codeByte, pure, lifted]
      rw [joinBitsOutput.split]
      split
      · rfl
      split
      · unfold uintOutput
        split
        · rename_i fits
          have same : {st with code := []} = st := by rw [← clean]
          simp only [Option.map_some, Option.bind_some, same]
          simpa only [same, bind, pure] using writeValue.store st b (bigEndian (unsigned xs * 2^shift.toNat + unsigned ys)
            width.toNat) (by
            simp only [bigEndian, List.length_map, List.length_reverse, List.length_range]
            omega)
        rfl
      rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
