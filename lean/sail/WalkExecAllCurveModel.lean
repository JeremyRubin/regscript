import WalkExecAllLoadModel

/-! Named domains use a CompactSize id without an additional debit.
  Explicit domains require exactly six fields and a successful domain
  service call. The callback is reached only after charging the work. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev CurveOracle := Nat → Bytes → Bool

def curveFee (width : Nat) :=
  VM.units (1+6*width) + 4*(VM.units width)^2

private def namedResult (fields : Bytes) (st : State) : Option State :=
  (VM.readCompact fields).bind fun (id, rest) =>
    if h : id < 2 then
      if rest.isEmpty then some {st with curve := .named ⟨id,h⟩} else none
    else none

def curveResult (oracle : CurveOracle) (width : UInt8) (fields : Bytes) (st : State) : Option State :=
  let w := width.toNat
  if w = 0 then namedResult fields st
  else if 66 < w ∨ fields.length ≠ 6*w ∨ fields.head? = some 0 then none
  else if st.remaining < curveFee w then none
  else if oracle w fields then some {st with
    remaining := st.remaining-curveFee w, curve := .explicit w fields}
  else none

theorem curveHeader {b : UInt8} (assigned : ReleaseEffectFields.kind b = some 35) :
    b = 0x55 := by
  unfold ReleaseEffectFields.kind at assigned
  split at assigned <;> first | contradiction | rfl

structure CurveEffects (oracle : CurveOracle) (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (pos : Nat) (width : UInt8) (fields : Bytes) (st : State),
    st.code = [] →
    effects.ordinary ords pos 0x55 (width::fields) st = curveResult oracle width fields st

theorem CurveEffects.named {oracle : CurveOracle} {effects : ReleaseControl.Effects State}
    (model : CurveEffects oracle effects) (ords : List Nat) (pos : Nat) (id : UInt8) (st : State)
    (clean : st.code = []) (valid : id = 0 ∨ id = 1) :
    effects.ordinary ords pos 0x55 [0,id] st =
      some {st with curve := .named (if id = 0 then 0 else 1)} := by
  rw [model.run _ _ _ _ _ clean]
  rcases valid with rfl | rfl <;> rfl

private def named : ReleaseMachine.Op Unit := do
  let id := (← ReleaseMachine.compactCode).toNat
  if h : id < 2 then ReleaseMachine.setCurve (.named ⟨id,h⟩) else failure

private def install (oracle : CurveOracle) (w : Nat) (fields : Bytes) : ReleaseMachine.Op Unit := do
  guard (fields.head? != some 0)
  ReleaseMachine.debit (curveFee w)
  guard (oracle w fields)
  ReleaseMachine.setCurve (.explicit w fields)

private def explicit (oracle : CurveOracle) (w : Nat) : ReleaseMachine.Op Unit := do
  guard (w ≤ 66)
  install oracle w (← ReleaseMachine.takeCode (6*w))

private def framed (op : ReleaseMachine.Op Unit) (fields : Bytes) (st : State) : Option State := do
  let (_, u) ← op {st with code := fields}
  guard u.code.isEmpty
  return u

private theorem named.store (fields : Bytes) (st : State) (clean : st.code = []) :
    framed named fields st = namedResult fields st := by
  simp only [framed, named, namedResult, bind, StateT.bind, ReleaseMachine.compactCode]
  cases parsed : VM.readCompact fields with
  | none => rfl
  | some pair =>
    obtain ⟨id, tail⟩ := pair
    have value : id.toUInt64.toNat = id :=
      UInt64.toNat_ofNat_of_lt' (loadCompactSpan parsed).2.2
    simp only [Option.bind_some, pure, value]
    by_cases valid : id < 2
    · rw [dif_pos valid, dif_pos valid]
      cases tail with
      | nil =>
        have reset : {st with code := []} = st := by rw [← clean]
        exact congrArg (fun t : State => some {t with curve := .named ⟨id,valid⟩}) reset
      | cons b bs => rfl
    rw [dif_neg valid, dif_neg valid]
    rfl

private theorem install.run (oracle : CurveOracle) (w : Nat) (fields : Bytes) (st : State) :
    install oracle w fields st =
      if fields.head? = some 0 then none
      else if st.remaining < curveFee w then none
      else if oracle w fields then some ((), {st with
        remaining := st.remaining-curveFee w, curve := .explicit w fields})
      else none := by
  simp only [install, bind, StateT.bind, guard, bne_iff_ne, ne_eq]
  by_cases zero : fields.head? = some 0
  · rw [if_pos zero, if_neg (fun h => h zero)]
    rfl
  rw [if_neg zero, if_pos zero]
  simp only [pure, StateT.pure, Option.bind_some, ReleaseMachine.debit]
  by_cases short : st.remaining < curveFee w
  · rw [if_neg (Nat.not_le_of_lt short), if_pos short]
    rfl
  rw [if_pos (Nat.le_of_not_lt short), if_neg short]
  cases oracle w fields <;> rfl

private theorem explicit.store (oracle : CurveOracle) (w : Nat) (fields : Bytes) (st : State)
    (clean : st.code = []) :
    framed (explicit oracle w) fields st =
      if 66 < w ∨ fields.length ≠ 6*w ∨ fields.head? = some 0 then none
      else if st.remaining < curveFee w then none
      else if oracle w fields then some {st with
        remaining := st.remaining-curveFee w, curve := .explicit w fields}
      else none := by
  simp only [framed, explicit, bind, StateT.bind]
  by_cases wide : 66 < w
  · rw [if_pos (Or.inl wide)]
    simp only [guard, if_neg (Nat.not_le_of_lt wide)]
    rfl
  simp only [guard, if_pos (Nat.le_of_not_lt wide), pure, StateT.pure,
    Option.bind_some, wide, false_or]
  by_cases short : fields.length < 6*w
  · have missing : ReleaseMachine.takeCode (6*w) {st with code := fields} = none := by
      simp [ReleaseMachine.takeCode, Wire.span, Nat.min_eq_right (Nat.le_of_lt short),
        Nat.ne_of_lt short]
    rw [missing, if_pos (Or.inl (Nat.ne_of_lt short))]
    rfl
  have read : ReleaseMachine.takeCode (6*w) {st with code := fields} = some
      (fields.take (6*w), {st with code := fields.drop (6*w)}) := by
    simp [ReleaseMachine.takeCode, Wire.span, Nat.min_eq_left (Nat.le_of_not_lt short)]
  simp only [read, Option.bind_some, install.run]
  by_cases exactSize : fields.length = 6*w
  · have taken : fields.take (6*w) = fields := List.take_of_length_le (by omega)
    have empty : fields.drop (6*w) = [] := List.drop_eq_nil_of_le (by omega)
    rw [taken, empty]
    simp only [exactSize, ne_eq, not_true, false_or]
    split
    · rfl
    split
    · rfl
    split
    · have reset : {st with code := []} = st := by rw [← clean]
      exact congrArg (fun t : State =>
        some {t with remaining := t.remaining-curveFee w, curve := .explicit w fields}) reset
    rfl
  rw [if_pos (Or.inl exactSize)]
  have remain : (fields.drop (6*w)).isEmpty = false := by
    simp; omega
  split
  · rfl
  split
  · rfl
  split
  · simp only [Option.bind_some, remain, Bool.false_eq_true, ↓reduceIte]
    rfl
  rfl

theorem CurveEffects.store (oracle : CurveOracle) (width : UInt8) (fields : Bytes)
    (st : State) (clean : st.code = []) :
    framed (if width.toNat = 0 then Replay.named else explicit oracle width.toNat) fields st =
      curveResult oracle width fields st := by
  dsimp only [curveResult]
  split
  · exact Replay.named.store fields st clean
  exact explicit.store oracle width.toNat fields st clean

end

run_cmd auditExecution

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
