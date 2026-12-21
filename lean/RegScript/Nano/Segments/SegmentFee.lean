import RegScript.Nano.Hashing.HashPosition

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open ControlBranch PresentedExecution MeterViews

theorem segmentFee (i : Input s extra) (regions : BorrowedRegions i) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (fuel : Nat) (room : fuel<2^32) :
    Option.Rel (fun g (q : Unit × ReleaseMachine.State) => holds i refs os g q.2 ∧
      Stable s 64 RawSpend.cells (workspace extra) f g)
      (run (PresentedWalk.cost s 64 RawSpend.cells (workspace extra) fuel 0) f) (ReleaseMachine.debit fuel st) := by
  let cs := RawSpend.cells
  let code := hashCharge s extra fuel 0 0
  have owns : run (PresentedWalk.cost s 64 cs (workspace extra) fuel 0) f=eval code f := correct code f
  rw [owns]
  have result := hashCharge_eq i regions.meter refs os f st old fuel 0 0 room
  have lift {x : Option (Frame (M s extra))} {y : Option ReleaseMachine.State}
      (h : Option.Rel (fun g t => holds i refs os g t ∧ Stable s 64 cs (workspace extra) f g) x y) :
      Option.Rel (fun g (q : Unit × ReleaseMachine.State) => holds i refs os g q.2 ∧ Stable s 64 cs (workspace extra) f g)
        x (y.map (fun v => ((),v))) := by cases h with | none => exact .none | some ok => exact .some ok
  have fee : ReleaseMachine.debit fuel st=(if fuel≤st.remaining then some (hashPaid st fuel 0 0) else none).map (fun t => ((),t)) := by
    by_cases paid : fuel≤st.remaining <;>simp [ReleaseMachine.debit,paid,hashPaid]
  rw [fee];exact lift result

end RegScript.NanoBase.MountedTrace
