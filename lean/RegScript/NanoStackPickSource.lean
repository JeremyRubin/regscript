import RegScript.NanoStackDepth
import RegScript.NanoMeterCharge

namespace RegScript.NanoBase.WalkStack
open ReleaseMachine

def erased (v : Bank) (age : Nat) (st : State) : State :=
  {st with banks:=st.banks.set 0 {v with values:=v.values.eraseIdx (v.values.length-1-age)}}

def picked (st : State) (age : Nat) (take : Bool) : Option (Bytes × State) := do
  let v ← st.banks[0]?
  let x ← BankStorage.peek v.values age
  let paid ← WalkMeter.chargeState st (VM.units x.length) 0
  if take then
    let t ← WalkMeter.chargeState paid (age*VM.units v.shape.stride) 0
    return (x,erased v age t)
  else return (x,paid)

private theorem lifted (v : Option α) (t : State) : (liftM v : Op α) t=v.map (fun x => (x,t)) := by cases v <;>rfl

private theorem charged (st : State) (amount : Nat) :
    debit amount st=(WalkMeter.chargeState st amount 0).map (fun t => ((),t)) := by
  by_cases paid : amount≤st.remaining <;>simp [debit,WalkMeter.chargeState,WalkMeter.paid,paid]

theorem picked_eq (st : State) (age : Nat) (take : Bool) : ReleaseMachine.stackAt age take st=picked st age take := by
  have read : peek 0 age st=((st.banks[0]?).bind (fun b => BankStorage.peek b.values age)).map (fun x => (x,st)) := by
    simp only [peek,bank,bind,StateT.bind]
    cases hit : st.banks[0]? with
    | none => rfl
    | some b =>
      change (liftM (BankStorage.peek b.values age) : Op Bytes) st=(BankStorage.peek b.values age).map _
      exact lifted _ _
  simp only [ReleaseMachine.stackAt,readBank,bind,StateT.bind,pure,StateT.pure,read,picked]
  cases installed : st.banks[0]? with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    cases chosen : BankStorage.peek v.values age with
    | none => rfl
    | some x =>
      simp only [Option.bind_some,Option.map_some,charged]
      cases funded : WalkMeter.chargeState st (VM.units x.length) 0 with
      | none => rfl
      | some paid =>
        have state : paid=WalkMeter.paid st (VM.units x.length) 0 := by unfold WalkMeter.chargeState at funded;split at funded <;>simp_all
        have has : bank 0 paid=some (v,paid) := by simp [bank,show paid.banks[0]?=some v by rw [state];exact installed]
        cases take
        · rfl
        · simp only [if_true,Option.map_some,Option.bind_some,StateT.bind,has,charged]
          simp only [bind,Option.bind_some]
          cases WalkMeter.chargeState paid (age*VM.units v.shape.stride) 0 <;>rfl

private theorem unchangedCode (st : State) (age : Nat) (take : Bool) (x : Bytes) (t : State)
    (found : picked st age take=some (x,t)) : t.code=st.code := by
  unfold picked at found
  obtain ⟨v,_,stage⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨a,_,stage⟩ := Option.bind_eq_some_iff.mp stage
  obtain ⟨paid,debit,stage⟩ := Option.bind_eq_some_iff.mp stage
  have code (s t : State) (n : Nat) (h : WalkMeter.chargeState s n 0=some t) : t.code=s.code := by
    unfold WalkMeter.chargeState at h;split at h
    · cases h;rfl
    · contradiction
  have same := code _ _ _ debit
  cases take
  · cases stage;exact same
  · obtain ⟨next,more,closed⟩ := Option.bind_eq_some_iff.mp stage
    cases closed;exact (code _ _ _ more).trans same

def stackResult (st : State) (tag : UInt8) (x : Bytes) (dst : Nat) (take : Bool) : Option State :=
  (ReleaseWords.numeric tag x).bind fun age => (picked st age.toNat take).bind fun value =>
    (ReleaseMachine.write dst value.1 value.2).map Prod.snd

private theorem framedWrite (dst : Nat) (x : Bytes) (st : State) (empty : st.code=[]) :
    FramedPolicy.finish (ReleaseMachine.write dst x st)=(ReleaseMachine.write dst x st).map Prod.snd := by
  cases saved : ReleaseMachine.write dst x st with
  | none => rfl
  | some p =>
    obtain ⟨u,t⟩ := p;cases u
    have clear := (congrArg State.code (MountedTrace.writeFields _ _ _ _ saved)).trans empty
    simp [FramedPolicy.finish,clear,guard]

theorem stackSource (host : ReleaseMachine.Host) (os : List Nat) (offset : Nat) (h tag : UInt8) (st : State) (take : Bool)
    (hdr : h.toNat/16=11) (cleared : ∀ x t,ReleaseMachine.source os.head? tag {st with code:=[]}=some (x,t) → t.code=[]) :
    ReleaseMachine.ordinary host os offset h [if take then 24 else 23,tag] st=
      (ReleaseMachine.source os.head? tag {st with code:=[]}).bind (fun p => stackResult p.2 tag p.1 (h.toNat%16) take) := by
  have routed : CSource.ReleaseRoute.wireArm (if take then 24 else 23)=.stackAt := by cases take <;>decide
  have flag : ((if take then (24:UInt8) else 23)==24)=take := by cases take <;>rfl
  rw [FramedPolicy.ordinary _ _ _ h _ [tag] _ hdr (by cases take <;>decide),routed]
  simp only [runArm,ReleaseWords.readNumber,bind,StateT.bind,flag,CSource.ReleaseEffects.choose_eq,effects,codeByte,pure,Option.bind_some,lifted]
  change FramedPolicy.finish ((((ReleaseMachine.source os.head? tag {st with code:=[]}).bind (fun q =>
    (ReleaseWords.numeric tag q.1).map (fun n => (n,q.2)))).bind (fun p =>
      (ReleaseMachine.stackAt p.1.toNat take p.2).bind (fun v => ReleaseMachine.write (h.toNat%16) v.1 v.2))))=_
  cases got : ReleaseMachine.source os.head? tag {st with code:=[]} with
  | none => rfl
  | some p =>
    obtain ⟨x,t⟩ := p
    simp only [Option.bind_some,stackResult]
    cases num : ReleaseWords.numeric tag x with
    | none => rfl
    | some n =>
      simp only [Option.map_some,Option.bind_some,picked_eq]
      cases selected : picked t n.toNat take with
      | none => rfl
      | some v =>
        obtain ⟨a,final⟩ := v
        exact framedWrite _ _ _ ((unchangedCode t n.toNat take a final selected).trans (cleared x t got))

end RegScript.NanoBase.WalkStack
