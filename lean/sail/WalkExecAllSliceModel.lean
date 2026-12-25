import WalkExecAllConstantModel
import WalkSliceModel
import RegScript.ReleaseSlice
import RegScript.Base

/-! PROGRAM selects the complete decoded leaf. Scalar slices extract a
  big-endian field, counting the offset and length in bytes or bits.
  All three formats charge by output width. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseSliceFields (Fields Form)

def sliceOut (v : Bytes) (byteMode : Bool) (start len out : Nat) : Option Bytes := do
  let unit := if byteMode then 8 else 1
  let i := start * unit
  let bits := len * unit
  guard (out > 0 ∧ bits ≤ 8*out ∧ i+bits ≤ 8*v.length)
  return VM.bigEndian (VM.field (VM.unsigned v) (8*v.length) i bits) out

def sliceValue (program : Bytes) (ord : Option Nat) (f : Fields) (start : Nat) (st : State) :=
  if f.program then
    if start+f.length ≤ program.length then some ((program.drop start).take f.length) else none
  else
    (SourceOp.value st.registers st.banks ord f.selector).bind fun xs =>
      sliceOut xs f.bytes start f.length f.width

def sliceResult (program : Bytes) (ord : Option Nat) (b : UInt8) (f : Fields) (st : State) :=
  (f.offset ord).bind fun start =>
    if f.width = 0 ∨ 520 < f.width ∨ st.remaining < (f.width+7)/8 then none
    else (sliceValue program ord f start st).bind fun xs =>
      writeValue {st with remaining := st.remaining-(f.width+7)/8} b xs

structure SliceEffects (program : Bytes) (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (pos : Nat) (b : UInt8) (args : Bytes) (f : Fields) (st : State),
    ReleaseSliceFields.instruction b args = some f → st.code = [] →
    effects.ordinary ords pos b args st = sliceResult program ords.head? b f st

structure SliceBounds (f : Fields) : Prop where
  start : f.start < 2^22
  length : f.length < 1024
  width : f.width < 1024
  program : f.program = true → f.bytes = true ∧ f.width = f.length
  scalar : f.program = false → f.width ≤ 255 ∧ f.start ≤ 255 ∧ f.length ≤ 255

variable {b : UInt8} {form : Form} {args program xs : Bytes} {f : Fields}
  {ord : Option Nat} {st : State} {start : Nat}

private theorem decoded (read : ReleaseSliceFields.decode form args = some f) :
    args.length = ReleaseSliceFields.size form ∧ SliceBounds f := by
  have shape := ReleaseSliceFields.program_shape form args f read
  unfold ReleaseSliceFields.decode at read
  split at read
  · rename_i flags s n
    simp only [bind, Option.bind_eq_some_iff] at read
    obtain ⟨_, _, hit⟩ := read
    cases hit
    have := s.toNat_lt
    have := n.toNat_lt
    have width : Slice.width (Slice.tag flags) (Slice.usual flags n) < 256 := by
      have := Slice.usual_small flags n
      have tag := Slice.tag_small flags
      unfold Slice.width
      split
      · assumption
      exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ tag)) (by decide)
    refine ⟨rfl, ?_, ?_, ?_, shape, ?_⟩
    · change s.toNat < 2^22
      omega
    · change n.toNat < 1024
      omega
    · exact Nat.lt_trans width (by decide)
    exact fun _ => ⟨Nat.le_of_lt_succ width, Nat.le_of_lt_succ s.toNat_lt,
      Nat.le_of_lt_succ n.toNat_lt⟩
  · rename_i flags s n w
    simp only [bind, Option.bind_eq_some_iff] at read
    obtain ⟨_, _, hit⟩ := read
    cases hit
    exact ⟨rfl, Nat.lt_trans s.toNat_lt (by decide), Nat.lt_trans n.toNat_lt (by decide),
      Nat.lt_trans w.toNat_lt (by decide), shape, fun _ =>
        ⟨Nat.le_of_lt_succ w.toNat_lt, Nat.le_of_lt_succ s.toNat_lt, Nat.le_of_lt_succ n.toNat_lt⟩⟩
  · rename_i indexed a b c d
    simp only [bind, Option.bind_eq_some_iff] at read
    obtain ⟨_, _, hit⟩ := read
    cases hit
    have := a.toNat_lt
    have := b.toNat_lt
    have := c.toNat_lt
    have := d.toNat_lt
    refine ⟨rfl, ?_, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), shape, ?_⟩
    · change (((a.toNat*256 + b.toNat)*256 + c.toNat)*256 + d.toNat) / 1024 < 2^22
      omega
    intro impossible
    contradiction
  · contradiction

theorem SliceBounds.decode (read : ReleaseSliceFields.decode form args = some f) :
    SliceBounds f := (decoded read).2

theorem sliceInstruction (read : ReleaseSliceFields.instruction b args = some f) :
    (b.toNat/16 = 3 ∧ args.length = 3 ∧ ReleaseSliceFields.decode .short args = some f) ∨
    (b.toNat/16 = 11 ∧ ∃ kind form raw, args = kind::raw ∧
      ReleaseSliceFields.policyForm kind = some form ∧ raw.length = ReleaseSliceFields.size form ∧
      ReleaseSliceFields.decode form raw = some f) := by
  unfold ReleaseSliceFields.instruction at read
  split at read
  · rename_i short
    exact .inl ⟨short, (decoded read).1, read⟩
  simp only [bind, guard, Option.bind_eq_some_iff] at read
  split at read
  · rename_i family
    cases args with
    | nil => simp at read
    | cons kind raw =>
      simp only [Option.bind_eq_some_iff] at read
      obtain ⟨_, _, form, tag, spec⟩ := read
      exact .inr ⟨family, kind, form, raw, rfl, tag, (decoded spec).1, spec⟩
  simp [failure] at read

theorem SliceBounds.instruction (read : ReleaseSliceFields.instruction b args = some f) :
    SliceBounds f := by
  rcases sliceInstruction read with ⟨_, _, spec⟩ | ⟨_, _, _, _, _, _, _, spec⟩ <;>
    exact SliceBounds.decode spec

theorem SliceBounds.offset (bounds : SliceBounds f)
    (small : ∀ i, ord = some i → i < 256) (hit : f.offset ord = some start) :
    start + f.length < 2^23 ∧ (f.program = false → start + f.length < 2^16) := by
  have step : start ≤ f.start + 255*f.length := by
    unfold ReleaseSliceFields.Fields.offset at hit
    split at hit
    · cases ord with
      | none => contradiction
      | some i =>
        cases hit
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (small i rfl))) _
    cases hit
    exact Nat.le_add_right _ _
  have := bounds.start
  have := bounds.length
  refine ⟨by omega, fun mode => ?_⟩
  have := bounds.scalar mode
  omega

theorem sliceOut.length {v : Bytes} {mode : Bool} {len out : Nat}
    (hit : sliceOut v mode start len out = some xs) : xs.length = out := by
  simp only [sliceOut, bind, Option.bind_eq_some_iff] at hit
  obtain ⟨_, _, value⟩ := hit
  cases value
  simp [VM.bigEndian]

theorem sliceValue.length (bounds : SliceBounds f)
    (hit : sliceValue program ord f start st = some xs) : xs.length = f.width := by
  unfold sliceValue at hit
  split at hit
  · rename_i mode
    split at hit
    · rename_i fits
      cases hit
      rw [List.length_take, List.length_drop, (bounds.program mode).2]
      omega
    contradiction
  obtain ⟨_, _, out⟩ := Option.bind_eq_some_iff.mp hit
  exact sliceOut.length out

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
