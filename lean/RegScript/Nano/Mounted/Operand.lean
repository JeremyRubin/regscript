import RegScript.Nano.Meter.MeteredOperand
import RegScript.Nano.Mounted.Values
import RegScript.Nano.Mounted.Meter
import RegScript.Nano.Control.ConditionDecision

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe ControlBranch OperandFrame TapeRefinement MeterViews PresentedExecution
private abbrev cs := RawSpend.cells

/-- A source may use temporary lanes in the caller's extension whenever
the transaction, cache and current domain remain represented. -/
theorem operandWithContext (i : Input s extra) (row : Layout Width (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (sel : UInt8)
    (h : holds i refs os f st) (pos : Positioned (ports s extra) origin pc len os f)
    (safe : BorrowedSafe i)
    (free : before (MountedSeed.store s extra) row)
    (scan : before (MountedSeed.scan s extra) row)
    (context : ∀ g bill,Stable s 64 cs (workspace extra) f bill → (∀ j,row.localPin j=none → g j=bill j) →
      i.context ((extension s cs extra).get g) st.cache st.curve)
    (control : ∀ j n (bound : j+n≤162+8*RoutineDepth.repeatLimit),
      before (PresentedWalk.controlField s 64 cs (workspace extra) j n bound) row)
    (borrow : ∀ slot,i.borrowed=some slot → before slot row) :
    Option.Rel (fun g (v : Bytes × ReleaseMachine.State) => valueOf row g=v.1 ∧ holds i refs os g v.2 ∧
      ∃ fee,Stable s 64 cs (workspace extra) f fee ∧ ∀ j,row.localPin j=none → g j=fee j)
      (eval (WalkValue.source (MountedSeed.store s extra) row (by decide)
        (fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0) sel.toNat (.action .skip)) f)
      (ReleaseMachine.source os.head? sel st) := by
  let w := workspace extra
  have related := WalkValue.metered_source s 64 cs w (by decide) row f st sel os.head?
    free h.1.values pos.ordinal h.1.counters h.1.room
  cases source : ReleaseMachine.source os.head? sel st with
  | none =>
    rw [source] at related
    have failed {α β : Type} {P : α → β → Prop} {z : Option α} (rel : Option.Rel P z none) : z=none := by cases rel;rfl
    rw [failed related]
    exact .none
  | some v =>
    obtain ⟨x,t⟩ := v
    obtain ⟨cost,rfl⟩ := ConditionLoad.sourceFuel 64 cs (by decide) _ st _ (ready i refs os f st h pos) sel x t source
    rw [source] at related
    have finish {physical : Option (Frame (M s extra))} {t : ReleaseMachine.State}
        {P : Frame (M s extra) → Bytes × ReleaseMachine.State → Prop}
        (prev : Option.Rel P physical (some (x,t))) (effect : ∀ g,P g (x,t) →
          valueOf row g=x ∧ holds i refs os g t ∧ ∃ bill,Stable s 64 cs w f bill ∧ ∀ j,row.localPin j=none → g j=bill j) :
        Option.Rel (fun g (v : Bytes × ReleaseMachine.State) => valueOf row g=v.1 ∧ holds i refs os g v.2 ∧
          ∃ bill,Stable s 64 cs w f bill ∧ ∀ j,row.localPin j=none → g j=bill j) physical (some (x,t)) := by
      cases prev with | some got => exact .some (effect _ got)
    apply finish related
    rintro g ⟨value,store,lanes,bill,stable,keep⟩
    have read {n} (port : Layout n (M s extra)) (off : before port row) : port.get g=port.get bill :=
      funext fun j => keep _ (off j)
    have ages := (congrArg (StoreFrame.ageFile 64 cs).get (read _ free)).trans (keptAges stable)
    refine ⟨value,stateEffect s extra i refs os f g st _ h (h.1.ages.keep ages) rfl store h.1.fits lanes ?_ rfl
      ((read _ scan).trans (MeterViews.scanned stable)) (context g bill stable keep)
      (fun j n b => (read _ (control j n b)).trans (MeterViews.field stable j n b))
      (fun slot used => (read _ (borrow slot used)).trans (MeterViews.view stable slot (safe slot used).1 (safe slot used).2)),
      bill,stable,keep⟩
    change st.remaining-cost<2^32
    exact Nat.lt_of_le_of_lt (Nat.sub_le ..) h.1.room

/-- Preserve the live execution relation as the real selector reads and
charges its operand. The destination is a temporary value row disjoint
from the tape, caller state, control registers and any borrowed ordinal. -/
theorem operand (i : Input s extra) (row : Layout Width (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (sel : UInt8)
    (h : holds i refs os f st) (pos : Positioned (ports s extra) origin pc len os f)
    (safe : BorrowedSafe i)
    (free : before (MountedSeed.store s extra) row)
    (scan : before (MountedSeed.scan s extra) row)
    (external : before (PresentedExecution.extension s cs extra) row)
    (control : ∀ j n (bound : j+n≤162+8*RoutineDepth.repeatLimit),
      before (PresentedWalk.controlField s 64 cs (workspace extra) j n bound) row)
    (borrow : ∀ slot,i.borrowed=some slot → before slot row) :
    Option.Rel (fun g (v : Bytes × ReleaseMachine.State) => valueOf row g=v.1 ∧ holds i refs os g v.2 ∧
      ∃ fee,Stable s 64 cs (workspace extra) f fee ∧ ∀ j,row.localPin j=none → g j=fee j)
      (eval (WalkValue.source (MountedSeed.store s extra) row (by decide)
        (fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0) sel.toNat (.action .skip)) f)
      (ReleaseMachine.source os.head? sel st) := by
  apply operandWithContext i row refs os f st sel h pos safe free scan _ control borrow
  intro g bill stable keep
  have inside : (extension s cs extra).get g=(extension s cs extra).get bill := funext fun k => keep _ (external k)
  have same : (extension s cs extra).get bill=(extension s cs extra).get f :=
    congrArg (fun v => (Product.right _ extra).get v) (MeterViews.external stable)
  exact (inside.trans same) ▸ h.1.context

end RegScript.NanoBase.MountedTrace
