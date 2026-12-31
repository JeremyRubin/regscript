import RegScript.Nano.Walk.Meter
import RegScript.Nano.Control.ControlBranch

namespace RegScript.NanoBase.WalkMeter
open CandidateProbe ExecMeter

def read (old : Layout 128 m) (f : Frame m) := unpack (bits (old.get f))

theorem read_eq (old : Layout 128 m) (f : Frame m) :
    old.get f=fun i => (encode (read old f)).getLsbD i.val := by
  have inv (v : BitVec 128) : encode (unpack v)=v := by simp only [encode,unpack];bv_normalize
  simp only [read,inv]
  funext i;exact (bits_at _ i).symm

/-- Read the four live lanes once. Unobserved adder scratch stays lazy
until a later instruction explicitly reads one of its internal gates. -/
def evaluate (old : Layout 128 m) (work : Layout Width m) (d : Counters) (f : Frame m) : Option (Frame m) :=
  (applyDelta (read old f) d).map fun next =>
    let original := Thunk.mk fun _ => run (body old work d) f
    let rest := fun j => if (work.localPin j).isSome then
      match original.get with | some g => g j | none => false else f j
    let lanes := encode next
    old.put rest (fun i => lanes.getLsbD i.val)

theorem evaluate_eq (old : Layout 128 m) (work : Layout Width m) (d : Counters) (f : Frame m)
    (off : ∀ i,work.localPin (old.pin i)=none) (apart : ∀ i,old.localPin (work.pin i)=none) :
    run (body old work d) f=evaluate old work d f := by
  have report := body_eq old work (read old f) d f off apart (read_eq old f)
  cases ran : run (body old work d) f with
  | none =>
    rw [ran,Option.map_none] at report
    cases cost : applyDelta (read old f) d with
    | none => simp [evaluate,cost]
    | some next => rw [cost] at report;contradiction
  | some g =>
    rw [ran,Option.map_some] at report
    cases cost : applyDelta (read old f) d with
    | none => rw [cost] at report;contradiction
    | some next =>
      rw [cost,Option.map_some] at report
      simp only [evaluate,cost,Option.map_some,Option.some.injEq]
      funext j
      cases here : old.localPin j with
      | some i =>
        simp only [Layout.put,here]
        exact (congrArg g (old.pin_read j i here)).symm.trans (congrFun (Option.some.inj report) i)
      | none =>
        cases scratch : work.localPin j with
        | some k => simp [Layout.put,here,scratch,ran];rfl
        | none => simp only [Layout.put,here,scratch,Option.isSome_none,Bool.false_eq_true,if_false]
                  exact outside old work d f g off apart ran j here scratch

def checked (old : Layout 128 m) (work : Layout Width m) (d : Counters)
    (off : ∀ i,work.localPin (old.pin i)=none) (apart : ∀ i,old.localPin (work.pin i)=none) : ControlBranch.Checked m :=
  let action : ControlBranch.Checked m := {
    body := fun _ => body old work d
    evaluate := evaluate old work d
    correct := fun f => evaluate_eq old work d f off apart }
  action.withRegions [.layout old, .layout work] (by
    intro f g ran j miss
    apply outside old work d f g off apart
    · exact (evaluate_eq old work d f off apart).trans ran
    · exact PinRegion.local_none (miss _ (by simp))
    · exact PinRegion.local_none (miss _ (by simp)))

def plan (old : Layout 128 m) (work : Layout Width m) (d : Counters)
    (off : ∀ i,work.localPin (old.pin i)=none) (apart : ∀ i,old.localPin (work.pin i)=none) : ControlBranch.Plan m :=
  .checked (checked old work d off apart)

end RegScript.NanoBase.WalkMeter
