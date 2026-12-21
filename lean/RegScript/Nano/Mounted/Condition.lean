import RegScript.Nano.Mounted.Meter
import RegScript.Nano.Control.ConditionViews

namespace RegScript.NanoBase.MountedTrace
open PresentedExecution OperandFrame TapeWalk TapeRefinement CandidateProbe MountedScan ControlBranch

set_option maxRecDepth 8192
private abbrev cs := RawSpend.cells

abbrev ConditionSafe (i : Input s extra) :=
  ∀ cell,i.borrowed=some cell → ConditionLoad.Free s 64 cs (workspace extra) cell

private theorem encoded (l : Layout 128 m) (f : Frame m) (v : ExecMeter.Counters)
    (raw : ExecMeter.unpack (bits (l.get f))=v) : l.get f=fun i => (ExecMeter.encode v).getLsbD i.val := by
  have eq (x : BitVec 128) : ExecMeter.encode (ExecMeter.unpack x)=x := by simp only [ExecMeter.encode,ExecMeter.unpack];bv_decide
  rw [←raw,eq]
  exact funext fun i => (bits_at _ i).symm

private theorem updated (i : Input s extra) (safe : ConditionSafe i) (arms : Handlers (M s extra)) (refs os)
    (f g : Frame (M s extra)) (st : ReleaseMachine.State) (h : holds i refs os f st) (pc fee : Nat)
    (pos : Positioned (ports s extra) origin pc len os f)
    (ran : run ((PresentedWalk.arms s 64 cs (workspace extra) (by decide) arms).loadCondition (pc+2)) f=some g)
    (counter : ExecMeter.unpack (bits ((PresentedWalk.counters s 64 cs (workspace extra)).get g))=ExecMeter.ofState (WalkMeter.paid st fee 0)) :
    holds i refs os g (WalkMeter.paid st fee 0) := by
  let w := workspace extra
  have get {k} (l : Layout k (M s extra)) (free : ConditionLoad.Free s 64 cs w l) : l.get g=l.get f :=
    ConditionLoad.view s 64 cs w (pc+2) (by decide) arms f g ran l free
  have sc := get _ (ConditionLoad.scanned s 64 cs w)
  have ext := congrArg (fun v => (Product.right _ extra).get v) (get _ (ConditionLoad.external s 64 cs w))
  have raw := get _ (ConditionLoad.control s 64 cs w 96 64 (by decide) (by decide))
  have cursor : streamAt s extra g=streamAt s extra f := congrArg (fun v => (bits v).toNat) raw
  have zero := congrFun (get _ (ConditionLoad.control s 64 cs w 161 1 (by decide) (by decide))) 0
  change g ((MountedCursor.guardSlot s 64 cs w).pin 0)=f ((MountedCursor.guardSlot s 64 cs w).pin 0) at zero
  rw [MountedCursor.guardPin] at zero
  have vals := ConditionLoad.values s 64 cs w (pc+2) (by decide) arms f g st os.head? (ready i refs os f st h pos) ran
  let next := WalkMeter.paid st fee 0
  have val : StoreHolds (StoreFrame.store 64 cs) ((MountedSeed.store s extra).get g) next :=
    ArithmeticCall.preservedStore vals next rfl rfl
  have bindings := CursorState.Bindings.transfer h.2.1 h.2.2 g (fun j =>
    get _ (ConditionLoad.control s 64 cs w (162+8*j.val) 8 (by have := j.isLt;omega) (by omega))) (fun cell src => get cell (safe cell src))
  have room := h.1.room
  exact ⟨⟨sc ▸ h.1.record,val,h.1.fits,encoded _ g _ counter,by change st.remaining-fee<2^32;omega,
      cursor ▸ h.1.atStream,cursor ▸ h.1.stream,ext ▸ h.1.context,zero.trans h.1.overflow⟩,bindings,h.2.2⟩

/-- The IF arm reads the exact scanned selector from the active raw
interval and returns the canonical branch decision and complete state. -/
theorem condition (i : Input s extra) (safe : ConditionSafe i) (arms : Handlers (M s extra)) (refs os)
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (h : holds i refs os f st)
    (pc len : Nat) (sel : UInt8) (hdr y z : Nat) (pos : Positioned (ports s extra) origin pc len os f)
    (tok : reader i pc len refs.length=.branch sel hdr y z) :
    let ops := PresentedWalk.arms s 64 cs (workspace extra) (by decide) arms
    Option.Rel (fun g (v : Bool × ReleaseMachine.State) => holds i refs os g v.2 ∧ g (ports s extra).condition=v.1)
      (run (ops.loadCondition (pc+2)) f) (do let (value,t) ← ReleaseMachine.source os.head? sel st;return (←ValueTest.choose value,t)) := by
  let w := workspace extra
  let ops := PresentedWalk.arms s 64 cs w (by decide) arms
  let p := ports s extra
  let machine := MountedSeed.store s extra
  let lanes := PresentedWalk.counters s 64 cs w
  dsimp only
  obtain ⟨_,_,record⟩ := h.1.record
  have byte := TapeBytes.conditionByte i.directory false (registers s i.admission).bytes.toList pc len refs.length sel hdr y z tok
  obtain ⟨inside,value⟩ := List.getElem?_eq_some_iff.mp byte
  have bound : pc+2<PresentedScan.cap s := by simpa using inside
  have raw : octet f (p.bytes (pc+2))=sel := (TapeBytes.byte s 64 cs w f i.admission record.2 (pc+2) bound).trans value
  let held := ready i refs os f st h pos
  have obs := ConditionLoad.decision s 64 cs w (by decide) arms f st os.head? held h.1.room (pc+2)
  change (run (ops.loadCondition (pc+2)) f).map (ConditionFrame.observe lanes p.condition) =
    (ReleaseMachine.source os.head? (octet f (p.bytes (pc+2))) st).bind _ at obs
  rw [raw] at obs
  cases src : ReleaseMachine.source os.head? sel st with
  | none =>
    rw [src,Option.bind_none] at obs
    cases ran : run (ops.loadCondition (pc+2)) f with
    | none => exact .none
    | some g => rw [ran] at obs;contradiction
  | some pair =>
    obtain ⟨line,t⟩ := pair
    obtain ⟨fee,rfl⟩ := ConditionLoad.sourceFuel 64 cs (by decide) (machine.get f) st os.head? held sel line t src
    rw [src,Option.bind_some] at obs
    cases chosen : ValueTest.choose line with
    | none =>
      simp only [bind,Option.bind_some,chosen,Option.bind_none]
      rw [chosen,Option.map_none] at obs
      cases ran : run (ops.loadCondition (pc+2)) f with
      | none => exact .none
      | some g => rw [ran] at obs;contradiction
    | some yes =>
      simp only [bind,Option.bind_some,chosen,pure]
      rw [chosen,Option.map_some] at obs
      cases ran : run (ops.loadCondition (pc+2)) f with
      | none => rw [ran] at obs;contradiction
      | some g =>
        rw [ran,Option.map_some,Option.some.injEq] at obs
        exact .some ⟨updated i safe arms refs os f g st h pc fee pos ran (congrArg Prod.fst obs),congrArg Prod.snd obs⟩

private theorem restrict {p q : α → β → Prop} {x : Option α} {y : Option β}
    (h : Option.Rel p x y) (use : ∀ a b,p a b → q a b) : Option.Rel q x y := by
  cases h with | none => exact .none | some pair => exact .some (use _ _ pair)

theorem chargedSteps (i : Input s extra) (safe : BorrowedSafe i) (testSafe : ConditionSafe i)
    (arms : Handlers (M s extra)) (defn : Bool) (base : Nat) (call : Call (M s extra))
    (host : ReleaseMachine.Host) (invoke : ReleaseControl.Invoke ReleaseMachine.State) :
    let ops := PresentedWalk.arms s 64 cs (workspace extra) (by decide) (PresentedExecution.handlers s cs extra arms)
    let e := TapeInvocation.relative base (MountedRelease.atBase host i.directory base)
    Operations i ops defn base call e invoke → Steps i ops defn base call e invoke := by
  dsimp only
  intro primitives
  refine {toOperations := primitives, condition := ?condition_, dispatch := ?dispatch_, debit := ?debit_}
  case dispatch_ =>
    intro refs os f st h pc len at_
    change Option.Rel _ (eval (PresentedWalk.costPlan s 64 cs (workspace extra) 1 1) f)
      (((ReleaseInterpreter.effects host).debit 1 st).map (ReleaseInterpreter.effects host).dispatch)
    rw [WalkMeter.dispatch_eq]
    exact restrict (charge i safe refs os f st h 1 1 (by decide)) (fun _ _ result => ⟨result.1,result.2 base pc len at_⟩)
  case debit_ =>
    intro refs os f st h pc len last w tok
    change Option.Rel _ (eval (PresentedWalk.costPlan s 64 cs (workspace extra) ((w+7)/8) 0) f)
      ((ReleaseInterpreter.effects host).debit ((w+7)/8) st)
    rw [WalkMeter.repeat_eq]
    have width := (TapeBytes.repeatFields _ _ _ _ _ _ _ _ tok).2
    exact restrict (charge i safe refs os f st h ((w+7)/8) 0 (by omega)) (fun _ _ result => result.1)

  case condition_ =>
    intro refs os f st held pc len sel h y z pos token
    exact condition i testSafe (PresentedExecution.handlers s cs extra arms) refs os f st held pc len sel h y z pos token

end RegScript.NanoBase.MountedTrace
