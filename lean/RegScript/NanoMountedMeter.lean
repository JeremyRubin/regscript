import RegScript.NanoMeterViews
import RegScript.NanoMountedEffects

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution TapeRefinement TapeWalk ControlBranch ExecMeter MeterViews

private abbrev cs := RawSpend.cells
abbrev BorrowedSafe (i : Input s extra) :=
  ∀ cell,i.borrowed=some cell → before cell (PresentedWalk.counters s 64 cs (workspace extra)) ∧
    before cell (PresentedWalk.meter s 64 cs (workspace extra))

private theorem paidStore (st : ReleaseMachine.State) (v : Frame m) (store : MachineStore m bs n) (fuel dispatch : Nat)
    (ok : StoreHolds store v st) : StoreHolds store v (WalkMeter.paid st fuel dispatch) :=
  ⟨ok.reg,ok.installed,ok.count,ok.capacity,ok.width,ok.variableWidth,ok.room,ok.occupied,ok.value⟩

private theorem advance (i : Input s extra) (safe : BorrowedSafe i) (refs : Ordinals (M s extra)) (os : List Nat)
    (f g : Frame (M s extra)) (st : ReleaseMachine.State) (fuel dispatch : Nat) (h : holds i refs os f st)
    (fixed : Stable s 64 cs (workspace extra) f g)
    (lanes : (PresentedWalk.counters s 64 cs (workspace extra)).get g=
      fun k => (encode (ofState (WalkMeter.paid st fuel dispatch))).getLsbD k.val) :
    holds i refs os g (WalkMeter.paid st fuel dispatch) := by
  let w := workspace extra
  have scanned := MeterViews.scanned fixed
  have work := MeterViews.external fixed
  have external := congrArg (fun v => (Product.right _ extra).get v) work
  have position := MeterViews.field fixed 96 64 (by decide)
  have same : streamAt s extra g=streamAt s extra f := congrArg (fun b => (bits b).toNat) position
  have zero := congrFun (MeterViews.field fixed 161 1 (by decide)) 0
  change g ((MountedCursor.guardSlot s 64 cs w).pin 0)=f ((MountedCursor.guardSlot s 64 cs w).pin 0) at zero
  rw [MountedCursor.guardPin] at zero
  have values := MeterViews.values fixed st h.1.values
  have scope := h.2.2
  have bindings := CursorState.Bindings.transfer h.2.1 scope g
    (fun j => MeterViews.field fixed (162+8*j.val) 8 (by have := j.isLt;omega))
    (fun cell value => MeterViews.view fixed cell (safe cell value).1 (safe cell value).2)
  have limit := h.1.room
  exact ⟨⟨scanned ▸ h.1.record,paidStore st _ _ fuel dispatch values,h.1.fits,lanes,
    by change st.remaining-fuel<2^32;omega,same ▸ h.1.atStream,same ▸ h.1.stream,external ▸ h.1.context,zero.trans h.1.overflow⟩,bindings,scope⟩

/-- The release debit, dispatch count, all represented register and
bank values and every live loop slot agree after the real meter. -/
theorem charge (i : Input s extra) (safe : BorrowedSafe i) (refs : Ordinals (M s extra)) (os : List Nat)
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (h : holds i refs os f st)
    (fuel dispatch : Nat) (bound : fuel<2^32) :
    Option.Rel (fun g t => holds i refs os g t ∧ ∀ origin pc len,Positioned (ports s extra) origin pc len os f →
      Positioned (ports s extra) origin pc len os g)
      (eval (PresentedWalk.costPlan s 64 cs (workspace extra) fuel dispatch) f)
      (WalkMeter.chargeState st fuel dispatch) := by
  let code := PresentedWalk.costPlan s 64 cs (workspace extra) fuel dispatch
  have eq := MeterViews.report s 64 cs (workspace extra) fuel dispatch f st h.1.counters bound h.1.room
  cases ran : eval code f with
  | none =>
    change (eval code f).map _=_ at eq
    rw [ran,Option.map_none] at eq
    cases fee : WalkMeter.chargeState st fuel dispatch with
    | none => exact .none
    | some t => rw [fee] at eq;contradiction
  | some g =>
    change (eval code f).map _=_ at eq
    rw [ran,Option.map_some] at eq
    by_cases paid : fuel≤st.remaining
    · rw [WalkMeter.chargeState,if_pos paid,Option.map_some] at eq
      rw [WalkMeter.chargeState,if_pos paid]
      have fixed := MeterViews.stable s 64 cs (workspace extra) fuel dispatch f g ran
      exact .some ⟨advance i safe refs os f g st fuel dispatch h fixed (Option.some.inj eq),
        fun _ _ _ pos => MeterViews.positioned fixed pos⟩
    · rw [WalkMeter.chargeState,if_neg paid] at eq;contradiction

private theorem restrict {p q : α → β → Prop} {x : Option α} {y : Option β}
    (h : Option.Rel p x y) (use : ∀ a b,p a b → q a b) : Option.Rel q x y := by
  cases h with | none => exact .none | some pair => exact .some (use _ _ pair)

theorem chargedSteps (i : Input s extra) (safe : BorrowedSafe i)
    (arms : Handlers (M s extra)) (defn : Bool) (base : Nat) (call : Call (M s extra))
    (host : ReleaseMachine.Host) (invoke : ReleaseControl.Invoke ReleaseMachine.State) :
    let ops := PresentedWalk.arms s 64 cs (workspace extra) (by decide) (PresentedExecution.handlers s cs extra arms)
    let e := TapeInvocation.relative base (MountedRelease.effects host i.directory)
    Operations i ops defn base call e invoke → Steps i ops defn base call e invoke := by
  dsimp only
  intro primitives
  refine {toOperations := primitives, dispatch := ?_, debit := ?_}
  · intro refs os f st h pc len at_
    change Option.Rel _ (eval (PresentedWalk.costPlan s 64 cs (workspace extra) 1 1) f)
      (((ReleaseInterpreter.effects host).debit 1 st).map (ReleaseInterpreter.effects host).dispatch)
    rw [WalkMeter.dispatch_eq]
    exact restrict (charge i safe refs os f st h 1 1 (by decide)) (fun _ _ result => ⟨result.1,result.2 base pc len at_⟩)
  · intro refs os f st h pc len last w tok
    change Option.Rel _ (eval (PresentedWalk.costPlan s 64 cs (workspace extra) ((w+7)/8) 0) f)
      ((ReleaseInterpreter.effects host).debit ((w+7)/8) st)
    rw [WalkMeter.repeat_eq]
    have width := (TapeBytes.repeatFields _ _ _ _ _ _ _ _ tok).2
    exact restrict (charge i safe refs os f st h ((w+7)/8) 0 (by omega)) (fun _ _ result => result.1)

end RegScript.NanoBase.MountedTrace
