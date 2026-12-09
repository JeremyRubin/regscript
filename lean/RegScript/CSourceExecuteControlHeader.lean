import RegScript.CSourceExecuteControlEnter
import RegScript.CSourcePolicyExecEffects

namespace RegScript.CSource.ExecuteControl
open Driver Step Native.Execute VM MixedExec Wire

/-- Each call sees the current physical reader, including interval changes
caused by frame exits. The unused reader from the last payload operation is
irrelevant to the machine projection. -/
def window (c : Step.State μ) : Reader := ⟨⟨some 0, c.limit.toNat⟩, c.pos.toNat⟩

def sync (c : Step.State (MixedExec.State σ)) : MixedExec.State σ :=
  {c.payload with code := window c}

theorem sync_view (e : Env σ) (c : Step.State (MixedExec.State σ)) :
    view e (sync c) = view e c.payload := rfl

theorem sync_valid (e : Env σ) (c : Step.State (MixedExec.State σ)) {max budget : Nat}
    (good : Valid e c.payload max budget) (live : (window c).Live e.program max) :
    Valid e (sync c) max budget := ⟨live, good.2⟩

theorem Rep.fields {c : Step.State μ} {t : Native.Execute.State} (rep : Rep c t) :
    t.pc = c.pos.toNat ∧ t.limit = c.limit.toNat ∧
      (if c.inLoop then some c.ordinal else none).map UInt8.toNat = t.ordinals.head? := by
  cases rep with
  | mk ids depth loops inLoop ordinal slots => cases ids <;> simp_all

theorem Rep.payload {c : Step.State μ} {s : Native.Execute.State} (rep : Rep c s) (p : ν) :
    Rep ({c with payload := p} : Step.State ν) s := by
  cases rep with
  | mk ids depth loops inLoop ordinal slots => exact .mk ids depth loops inLoop ordinal slots

private def selected (f : Operand.Fetch σ) (e : Env σ) (c : Step.State (MixedExec.State σ)) (sel : UInt8) :=
  let ord := if c.inLoop then some c.ordinal else none
  (Operand.source f e.layout c.payload.cells.memory ord sel).map (·.bytes c.payload.cells.memory)

private theorem selected_eq (f : Operand.Fetch σ) (e : Env σ) (sized : Operand.Sized e.d)
    {c : Step.State (MixedExec.State σ)} {s : Native.Execute.State} (rep : Rep c s)
    {max budget : Nat} (good : Valid e c.payload max budget) (sel : UInt8) :
    selected f e c sel = (view e c.payload).source s.ordinals.head? sel := by
  obtain ⟨_, _, ⟨free, owns⟩, resident, _⟩ := good
  let ord := if c.inLoop then some c.ordinal else none
  have rel := Operand.source_eq f e.d sized e.layout c.payload.cells free owns resident
    {c.payload.base with work := c.payload.work.remaining.toNat, site := c.payload.cache.site.toNat,
                          stream := c.payload.stream.unread e.witness} ord sel
  change Option.Rel _ _ ((view e c.payload).source (ord.map UInt8.toNat) sel) at rel
  rw [← rep.fields.2.2]
  change (Operand.source _ _ _ ord _).map _ = _
  generalize ha : Operand.source f e.layout c.payload.cells.memory ord sel = a at rel ⊢
  change a.map _ = (view e c.payload).source (ord.map UInt8.toNat) sel
  generalize hb : (view e c.payload).source (ord.map UInt8.toNat) sel = b at rel ⊢
  cases rel with
  | none => rfl
  | some h => simp [h.2]

private def repeatPay (count length : UInt8) (w : Charge.Work) : Option Charge.Work := do
  let (ok, paid) ← Charge.chargeRepeat .word64 count length w
  if ok then return paid else none

private theorem repeatPay_eq (count length : UInt8) (w : Charge.Work) :
    repeatPay count length w = if 2 ≤ count.toNat ∧ 0 < length.toNat
      then PolicyExec.pay (units length.toNat) w else none := by
  unfold repeatPay PolicyExec.pay
  rw [Charge.repeat_eq, CControl.charge_correct, Charge.debit_eq]
  have bound := length.toNat_lt
  have small : units length.toNat ≠ 65535 := by simp [units]; omega
  by_cases ok : 2 ≤ count.toNat ∧ 0 < length.toNat
  · simp [ok, small]
  · simp [ok]

inductive FrameControl where
  | branch (sel : UInt8) (width yes no : Nat)
  | loop (count length : UInt8)

/-- A control frame is decoded from the physical reader. The caller charges
dispatch once before running this continuation. Rejection projects to none. -/
def control (fetch : Operand.Fetch σ) (e : Env σ) (c : Step.State (MixedExec.State σ)) :
    FrameControl → Option (Step.State (MixedExec.State σ)) :=
  fun fr => match fr with
    | .branch sel width yes no => do
      guard ((c.depth - c.loops).toNat < cEnumValue! "MAX_IF")
      let bytes ← selected fetch e c sel
      let takeYes ← match bytes with
        | [] => some false
        | [1] => some true
        | _ => none
      enterBranch c (c.pos.toNat + width) yes no takeYes
    | .loop count length => do
      guard (c.loops.toNat < cEnumValue! "MAX_REPEAT")
      let paid ← repeatPay count length c.payload.work
      enterRepeat {c with payload.work := paid} (c.pos.toNat + 3) count length


/-- Reference continuations for a decoded control instruction. The link to
executionStep below checks the dispatch and the initial debit as well. -/
def FrameControl.proceed (fr : FrameControl) (s : Native.Execute.State) (paid : Machine) :
    Option (Native.Execute.State × Machine) := do
  match fr with
  | .branch sel width yes no =>
    guard (ifs s.frames < 32)
    let start := s.pc + width
    let split := start + yes
    let stop := split + no
    let fs := (⟨s.limit, stop, 0, 0, 0⟩ : Saved) :: s.frames
    match ← paid.source s.ordinals.head? sel with
    | [1] => return (⟨start, split, fs, s.ordinals⟩, paid)
    | [] => return (⟨split, stop, fs, s.ordinals⟩, paid)
    | _ => none
  | .loop count len =>
    guard (loops s.frames < 4 && count.toNat ≥ 2 && len.toNat > 0)
    let next ← paid.debit (units len.toNat)
    let start := s.pc + 3
    let stop := start + len.toNat
    return (⟨start, stop, ⟨s.limit, stop, s.ordinals.headD 0, len.toNat, count.toNat⟩ :: s.frames,
      0 :: s.ordinals⟩, next)

def FrameControl.fits (s : Native.Execute.State) : FrameControl → Prop
  | .branch _ w y n => s.pc + w + y + n ≤ s.limit
  | .loop _ len => s.pc + 3 + len.toNat ≤ s.limit

def Related (e : Env σ) (max budget : Nat) (c : Step.State (MixedExec.State σ))
    (t : Native.Execute.State × Machine) : Prop :=
  Rep c t.1 ∧ Valid e c.payload max budget ∧ view e c.payload = t.2

theorem control_eq (fetch : Operand.Fetch σ) (e : Env σ) (sized : Operand.Sized e.d)
    {c : Step.State (MixedExec.State σ)} {s : Native.Execute.State} {max budget : Nat}
    (rep : Rep c s) (good : Valid e c.payload max budget) (small : budget < 2^32)
    (fr : FrameControl) (fits : fr.fits s) (narrow : s.limit < 2^32) :
    Option.Rel (Related e max budget) (control fetch e c fr) (fr.proceed s (view e c.payload)) := by
  have pos := rep.fields.1
  obtain ⟨loopCount, ifCount, _, _, _⟩ := rep.counts
  cases fr with
  | branch sel width yes no =>
    simp only [control, FrameControl.proceed, ifCount, selected_eq fetch e sized rep good]
    by_cases room : ifs s.frames < 32
    · simp only [guard, room, ↓reduceIte, pure, bind, Option.bind_some]
      cases src : (view e c.payload).source s.ordinals.head? sel with
      | none => exact .none
      | some bytes =>
        simp only [Option.bind_some]
        have entered (takeYes : Bool) := enterBranch_rep rep (s.pc + width) yes no takeYes room fits narrow
        rw [← pos]
        cases bytes with
        | nil =>
          obtain ⟨next, out, payload, ok⟩ := entered false
          simp only [out]
          exact .some ⟨ok, payload ▸ good, by rw [payload]⟩
        | cons b bs =>
          by_cases one : b = 1
          · subst b
            cases bs with
            | nil =>
              obtain ⟨next, out, payload, ok⟩ := entered true
              simp only [out]
              exact .some ⟨ok, payload ▸ good, by rw [payload]⟩
            | cons => exact .none
          · simp [one]
    · simp [guard, room, failure]
  | loop count len =>
    simp only [control, FrameControl.proceed, loopCount, repeatPay_eq]
    by_cases room : loops s.frames < 4
    · by_cases ok : 2 ≤ count.toNat ∧ 0 < len.toNat
      · simp only [room, ok.1, ok.2, decide_true, Bool.and_self, guard, ↓reduceIte, pure,
          bind, Option.bind_some]
        have eq := PolicyExec.pay_eq e c.payload (units len.toNat) good small
        apply PolicyExec.relBind eq
        intro w vm paid
        let d : Step.State (MixedExec.State σ) := {c with payload.work := w}
        have drep : Rep d s := rep.payload _
        have live : count ≠ 0 := by intro h; simp [h] at ok
        obtain ⟨next, call, payload, represented⟩ := enterRepeat_rep drep (s.pc + 3) count len room live fits narrow
        rw [← pos]
        change Option.Rel _ (enterRepeat d _ _ _) _
        rw [call]
        exact .some ⟨represented, payload ▸ paid.1, by rw [payload]; exact paid.2⟩
      · have bad : ¬ (2 ≤ count.toNat ∧ 0 < len.toNat) := ok
        simp [room, bad, guard, failure]
    · simp [room, guard, failure]

/-- Entry-point call including the ordinary dispatch debit. -/
def charged (fetch : Operand.Fetch σ) (e : Env σ) (c : Step.State (MixedExec.State σ))
    (fr : FrameControl) : Option (Step.State (MixedExec.State σ)) := do
  let work ← PolicyExec.pay ScanHeader.dispatchCost c.payload.work
  control fetch e {c with payload.work := work} fr

theorem charged_eq (fetch : Operand.Fetch σ) (e : Env σ) (sized : Operand.Sized e.d)
    {c : Step.State (MixedExec.State σ)} {s : Native.Execute.State} {max budget : Nat}
    (rep : Rep c s) (good : Valid e c.payload max budget) (small : budget < 2^32)
    (fr : FrameControl) (fits : fr.fits s) (narrow : s.limit < 2^32) :
    Option.Rel (Related e max budget) (charged fetch e c fr)
      (((view e c.payload).debit 1).bind (fr.proceed s)) := by
  unfold charged
  change Option.Rel _ ((PolicyExec.pay 1 c.payload.work).bind _) _
  apply PolicyExec.relBind (PolicyExec.pay_eq e c.payload 1 good small)
  intro w vm paid
  rw [← paid.2]
  exact control_eq fetch e sized (rep.payload _) paid.1 small fr fits narrow

end RegScript.CSource.ExecuteControl
