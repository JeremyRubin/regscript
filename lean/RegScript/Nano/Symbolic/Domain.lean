import RegScript.Nano.Symbolic.Literal
import RegScript.ReleasePolicy

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide

def setDomain (d : VM.Domain) : Handler :=
  lastStep fun s => .done {s with curve := d}

theorem setDomain_eq (env : BVExpr.Assignment) (ctx : VM.Context) (d : VM.Domain) :
    Correct env ctx (setDomain d) (ReleaseMachine.setCurve d) := by
  unfold setDomain
  apply lastStep_eq
  intro args s t h
  exact .some {h with curve := rfl}

def curve (host : ReleaseMachine.Host) : Handler :=
  nextByte fun width =>
    let w := width.toNat
    if w = 0 then
      compact fun id =>
        if h : id.toNat < 2 then setDomain (.named ⟨id.toNat,h⟩) else fun _ _ => .reject
    else
      ensure (w ≤ 66) <|
      span (6*w) fun fields =>
      ensure (fields.head? != some 0) <|
      charge (VM.units (1+6*w) + 4*(VM.units w)^2) <|
      ensure (host.domain w fields) (setDomain (.explicit w fields))

theorem curve_eq (env : BVExpr.Assignment) (host : ReleaseMachine.Host) :
    Correct env host.context (curve host) (ReleaseMachine.curve false host) := by
  simp only [curve, ReleaseMachine.curve, CSource.ReleaseEffects.choose_eq,
    CSource.ReleaseEffects.takeCode_eq, CSource.ReleaseEffects.compactCode_eq,
    ReleaseMachine.effects]
  apply nextByte_eq
  intro width
  split
  · apply compact_eq
    intro id
    split
    · exact setDomain_eq _ _ _
    · intro args s t _
      exact .none
  · exact ensure_eq _ fun _ => span_eq _ fun _ => ensure_eq _ fun _ =>
      charge_eq _ (ensure_eq _ fun _ => setDomain_eq _ _ _)

end RegScript.NanoBase.Symbolic.Frame
