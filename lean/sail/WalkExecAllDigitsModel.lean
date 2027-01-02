import ExecDigitsDecode
import WalkExecAllConstantModel
import RegScript.ReleaseDigitFields
import RegScript.Base

/-! DIGITS reads a packed selector and emits one byte per big-endian
  field. The length check precedes the per-digit debit and write. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def digitsOutput (xs : Bytes) (off width count : Nat) : Bytes :=
  (List.range count).map fun i =>
    (VM.field (VM.unsigned xs) (8*xs.length) (off + i*width) width).toUInt8

theorem digitsOutput.length (xs : Bytes) (off width count : Nat) :
    (digitsOutput xs off width count).length = count := by
  simp [digitsOutput]

def digitsResult (ord : Option Nat) (b hi lo off : UInt8) (st : State) :=
  let f := ReleaseDigitFields.decode hi lo
  (SourceOp.value st.registers st.banks ord f.source).bind fun xs =>
    if 8*xs.length < off.toNat+f.width.toNat*f.count ∨ st.remaining < f.count then none
    else writeValue {st with remaining := st.remaining-f.count} b
      (digitsOutput xs off.toNat f.width.toNat f.count)

structure DigitsEffects (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (pos : Nat) (b x lo : UInt8) (extra : Bytes) (hi off : UInt8)
      (ok : Bool) (st : State),
    b.toNat/16 = 9 → BaseOp.DigitEncoding x extra hi off ok → st.code = [] →
    effects.ordinary ords pos b (x::lo::extra) st =
      if ok then digitsResult ords.head? b hi lo off st else none

private def checkedDigits (xs : Bytes) (off width count : Nat) : Option Bytes := do
  guard (1 ≤ width ∧ width ≤ 8 ∧ 1 ≤ count ∧ count ≤ 64 ∧ off+width*count ≤ 8*xs.length)
  return digitsOutput xs off width count

theorem DigitsEffects.store (ord : Option Nat) (b hi lo off : UInt8) (st : State)
    (clean : st.code = []) :
    let f := ReleaseDigitFields.decode hi lo
    (do
      let (_, u) ← (do
        let xs ← ReleaseMachine.source ord f.source
        let out ← liftM (checkedDigits xs off.toNat f.width.toNat f.count)
        ReleaseMachine.debit f.count
        ReleaseMachine.write (b.toNat % 16) out : ReleaseMachine.Op Unit) {st with code := []}
      guard u.code.isEmpty
      return u) = digitsResult ord b hi lo off st := by
  intro f
  have lifted (v : Option Bytes) (s : State) :
      (liftM v : ReleaseMachine.Op Bytes) s = v.map (fun xs => (xs, s)) := by
    cases v <;> rfl
  have bounds : 1 ≤ f.count ∧ f.count ≤ 64 ∧ 1 ≤ f.width.toNat ∧ f.width.toNat ≤ 8 :=
    (ReleaseDigitFields.bounds hi lo).2
  obtain ⟨low, high, narrow, wide⟩ := bounds
  simp only [digitsResult, bind, StateT.bind, SourceOp.value.release,
    ← show f = ReleaseDigitFields.decode hi lo from rfl]
  cases SourceOp.value st.registers st.banks ord f.source with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.bind_some, lifted, checkedDigits, low, high, narrow, wide,
      true_and, guard, bind, ReleaseMachine.debit]
    by_cases room : off.toNat+f.width.toNat*f.count ≤ 8*xs.length
    · by_cases enough : f.count ≤ st.remaining
      · simp only [room, enough, ↓reduceIte, pure, Option.map_some, Option.bind_some,
          if_neg (show ¬(8*xs.length < off.toNat+f.width.toNat*f.count ∨ st.remaining < f.count)
            by omega)]
        let paid := {st with remaining := st.remaining-f.count}
        let out := digitsOutput xs off.toNat f.width.toNat f.count
        have same : {paid with code := []} = paid := by unfold paid; rw [← clean]
        have fits : out.length ≤ 520 := by unfold out; rw [digitsOutput.length]; omega
        exact (writeValue.store paid b out fits).trans (congrArg (fun t => writeValue t b out) same)
      simp [room, enough, Nat.lt_of_not_ge enough]
    simp [room, failure, Nat.lt_of_not_ge room]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
