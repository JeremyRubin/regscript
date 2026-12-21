import RegScript.Nano.Mounted.Operand
import RegScript.Nano.Operand.Bounds
import RegScript.Nano.Walk.Equal

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame MeterViews PresentedExecution TapeRefinement ControlBranch
private abbrev cs := RawSpend.cells

/-- Operand reads may debit the budget and fill one temporary. The
second selector still sees the same physical program and loop cursor. -/
theorem operandPosition (s : PresentedFrame.Shape) (extra : Nat)
    (row : Layout Width (M s extra)) (f bill g : Frame (M s extra))
    (pos : Positioned (ports s extra) base pc len os f)
    (stable : Stable s 64 cs (workspace extra) f bill)
    (keep : ∀ j,row.localPin j=none → g j=bill j)
    (store : before (MountedSeed.store s extra) row)
    (control : ∀ j n (b : j+n≤162+8*RoutineDepth.repeatLimit),
      before (PresentedWalk.controlField s 64 cs (workspace extra) j n b) row) :
    Positioned (ports s extra) base pc len os g := by
  let w := workspace extra
  let p := ports s extra
  have first := MeterViews.positioned stable pos
  have read {n} (port : Layout n (M s extra)) (off : before port row) :
      port.get g=port.get bill := funext fun j => keep _ (off j)
  have ord : p.ordinal.get g=p.ordinal.get bill :=
    read _ (fun j => store ((StoreFrame.ordinalLayout 64 cs).pin j))
  have flag : g p.ordinalPresent=bill p.ordinalPresent := keep _ (store (StoreFrame.ordinalPresent 64 cs))
  refine ⟨(read _ (control 64 32 (by decide))).trans first.base,
    (read _ (control 0 32 (by decide))).trans first.cursor,
    (read _ (control 32 32 (by decide))).trans first.endPos,?_⟩
  change (if g p.ordinalPresent then some (bits (p.ordinal.get g)).toNat else none)=os.head?
  rw [flag,ord]
  exact first.ordinal

/-- Compare both live values after the public fee. On success, retain
the entire funded machine relation, including all receipt lanes. -/
theorem equalCharge (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (safe : BorrowedSafe i)
    (left right : Layout Width (M s extra)) (x y : Bytes) (lx : valueOf left f=x) (ry : valueOf right f=y)
    (bx : x.length≤520) (by_ : y.length≤520)
    (clean : ∀ row∈[left,right],before row (PresentedWalk.counters s 64 cs (workspace extra)) ∧
      before row (PresentedWalk.meter s 64 cs (workspace extra))) :
    Option.Rel (holds i refs os)
      (eval (WalkEqual.finish left right (fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0)) f)
      ((WalkMeter.chargeState st (VM.units (max x.length y.length)) 0).bind (fun t => if x=y then some t else none)) := by
  let w := workspace extra
  let fuel := VM.units (max x.length y.length)
  have fee : run (PresentedWalk.cost s 64 cs w fuel 0) f=eval (PresentedWalk.costPlan s 64 cs w fuel 0) f :=
    correct (PresentedWalk.costPlan s 64 cs w fuel 0) f
  have retained (g) (ran : run (PresentedWalk.cost s 64 cs w fuel 0) f=some g) :
      valueOf left g=x ∧ valueOf right g=y := by
    have fixed := stable s 64 cs w fuel 0 f g (fee.symm.trans ran)
    have read (row) (mem : row∈[left,right]) : valueOf row g=valueOf row f :=
      congrArg (BankProgram.decodeRow 520) (view fixed row (clean row mem).1 (clean row mem).2)
    exact ⟨(read left (by simp)).trans lx,(read right (by simp)).trans ry⟩
  rw [WalkEqual.finish_eq _ _ _ _ x y lx ry bx by_ retained,fee]
  have bound : fuel<2^32 := by dsimp [fuel,VM.units];omega
  have paid := charge i safe refs os f st old fuel 0 bound
  have comparePaid {a : Option (Frame (M s extra))} {b : Option ReleaseMachine.State}
      {P : Frame (M s extra) → ReleaseMachine.State → Prop}
      (rel : Option.Rel P a b) (done_ : ∀ g t,P g t → holds i refs os g t) :
      Option.Rel (holds i refs os) (a.bind (fun g => if x=y then some g else none))
        (b.bind (fun t => if x=y then some t else none)) := by
    cases rel with
    | none => exact .none
    | some got =>
      by_cases same : x=y
      · simp only [Option.bind_some,if_pos same];exact .some (done_ _ _ got)
      · simp only [Option.bind_some,if_neg same];exact .none
  exact comparePaid paid (fun _ _ ok => ok.1)

end RegScript.NanoBase.MountedTrace
