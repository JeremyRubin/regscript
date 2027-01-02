import WalkExecAllSliceModel
import ExecSliceNormalize

/-! Reduce the release slice handler to its paid write. A decoded
  scalar width already fits the one-byte field, even before execution
  rejects zero widths and out-of-range inputs. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open SliceOp (sliceOut)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private def chargeSlice (st : State) (cost : Nat) : Option State :=
  if cost ≤ st.remaining then some {st with code := [], remaining := st.remaining-cost} else none

private def finishSlice (b : UInt8) (xs : Bytes) (st : State) : Option State := do
  let (_, u) ← ReleaseMachine.write (b.toNat%16) xs st
  guard u.code.isEmpty
  return u

theorem SliceEffects.store (program : Bytes) (ord : Option Nat) (b : UInt8)
    (f : ReleaseSliceFields.Fields) (st : State) (bounds : SliceBounds f) (clean : st.code = []) :
    (do
      let start ← f.offset ord
      guard (0 < f.width ∧ f.width ≤ 520)
      let paid ← chargeSlice st (VM.units f.width)
      if f.program then
        guard (start+f.length ≤ program.length)
        finishSlice b ((program.drop start).take f.length) paid
      else
        guard (f.width ≤ 255)
        let (v, u) ← ReleaseMachine.source ord f.selector paid
        let xs ← sliceOut v f.bytes start f.length f.width
        finishSlice b xs u) = sliceResult program ord b f st := by
  simp only [bind, sliceResult, VM.units, chargeSlice]
  apply congrArg (Option.bind (f.offset ord))
  funext start
  by_cases width : 0 < f.width ∧ f.width ≤ 520
  · by_cases enough : (f.width+7)/8 ≤ st.remaining
    · rw [if_neg (show ¬(f.width = 0 ∨ 520 < f.width ∨ st.remaining < (f.width+7)/8) by omega)]
      have save (xs : Bytes) (fits : xs.length ≤ 520) :
          finishSlice b xs {st with code := [], remaining := st.remaining-(f.width+7)/8} =
          writeValue {st with remaining := st.remaining-(f.width+7)/8} b xs := by
        let paid := {st with remaining := st.remaining-(f.width+7)/8}
        have same : {paid with code := []} = paid := by unfold paid; rw [← clean]
        exact (writeValue.store paid b xs fits).trans (congrArg (fun t => writeValue t b xs) same)
      simp only [guard, width, enough, ↓reduceIte, pure, Option.bind_some, sliceValue]
      cases mode : f.program with
      | true =>
        by_cases room : start+f.length ≤ program.length
        · simp only [room, ↓reduceIte, Option.bind_some]
          apply save
          have := (bounds.program mode).2
          rw [List.length_take]
          omega
        simp [room, failure]
      | false =>
        have cap := (bounds.scalar mode).1
        simp only [Bool.false_eq_true, cap, ↓reduceIte, Option.bind_some, SourceOp.value.release,
          Option.map_eq_bind, Option.bind_assoc, Function.comp_def]
        apply congrArg (Option.bind (SourceOp.value st.registers st.banks ord f.selector))
        funext v
        cases hit : sliceOut v f.bytes start f.length f.width with
        | none => rfl
        | some xs => exact save xs (by rw [sliceOut.length hit]; exact width.2)
    simp only [guard, width, enough, and_self, ↓reduceIte, pure, Option.bind_some, Option.bind_none,
      if_pos (show f.width = 0 ∨ 520 < f.width ∨ st.remaining < (f.width+7)/8 by omega)]
  simp only [guard, width, ↓reduceIte, failure, Option.bind_none,
    if_pos (show f.width = 0 ∨ 520 < f.width ∨ st.remaining < (f.width+7)/8 by omega)]

theorem sliceResult.badSelector (program : Bytes) (ord : Option Nat) (b : UInt8)
    (f : ReleaseSliceFields.Fields) (st : State) (source : f.selector = 15)
    (scalar : f.program = false) : sliceResult program ord b f st = none := by
  have missing : SourceOp.value st.registers st.banks ord 15 = none := by
    simp [SourceOp.value, SourceOp.immediateValue]
  unfold sliceResult
  cases f.offset ord with
  | none => rfl
  | some i =>
    simp only [Option.bind_some, sliceValue, scalar, Bool.false_eq_true, ↓reduceIte,
      source, missing, Option.bind_none, ite_self]

theorem SliceInstruction.policyFields {kind : UInt8} {form : ReleaseSliceFields.Form}
    {raw : Bytes} {f : ReleaseSliceFields.Fields}
    (tag : ReleaseSliceFields.policyForm kind = some form)
    (spec : SliceOp.decodeWire form raw = some f) :
    raw.length = 4 ∧ kind ≠ 0x32 ∧ ReleaseSliceFields.decode form raw = some f ∧
      SliceOp.invalid form (raw.headD 0) f = false := by
  have long : SliceOp.compact form raw = false ∧ SliceOp.formCode form ≠ 48 ∧
      ReleaseSliceFields.size form = 4 := by
    unfold ReleaseSliceFields.policyForm at tag
    split at tag <;> cases tag <;> simp [SliceOp.compact, SliceOp.formCode, ReleaseSliceFields.size]
  unfold SliceOp.decodeWire at spec
  rw [if_neg (by simp [long.1])] at spec
  exact ⟨(sliceSize spec).trans long.2.2, by rintro rfl; contradiction, spec,
    by rw [SliceOp.invalid, if_pos long.2.1]⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
