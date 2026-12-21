import RegScript.Nano.Curve.Installation

namespace RegScript.NanoBase.RawSpend
open MountedTrace TransactionFields CandidateProbe ControlBranch TapeWalk

/-- The wire scanner may frame widths up to 255. Executing a width
larger than the six stored 66-byte fields rejects before the fee. -/
theorem wideCurveAtom (s : PresentedFrame.Shape) (tx : Host.Tx) (refs os)
    (i : Input s (TransactionArm.extra (shape tx)))
    (f : Frame (TransactionArm.M (shape tx) s)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (host : ReleaseMachine.Host) (h b : UInt8) (fields : Bytes) (big : 66<b.toNat) (pc len count depth offset : Nat)
    (defs : Bool) (call : Call (TransactionArm.M (shape tx) s)) (fam : h.toNat/16=11)
    (token : reader i pc len refs.length=.atom count (.ordinary h (35::b::fields))) :
    let t := shape tx
    let ext := TransactionArm.extra t
    let arm := PresentedWalk.arms s 64 cells (TransactionArm.span t) (by decide) (PresentedExecution.handlers s cells ext (handlers t s))
    Option.Rel (holds i refs os) (eval (atom (ports s ext) arm defs call pc count refs depth) f)
      (ReleaseMachine.ordinary host os offset h (35::b::fields) st) := by
  dsimp only
  let t := shape tx
  obtain ⟨_,bytes⟩ := ordinaryPins i refs os f st old token
  have hd : octet f ((ports s (TransactionArm.extra t)).bytes pc)=h := bytes 0 (by simp)
  have op : octet f ((ports s (TransactionArm.extra t)).bytes (pc+1))=35 := bytes 1 (by simp)
  have bval : octet f ((ports s (TransactionArm.extra t)).bytes (pc+2))=b := bytes 2 (by simp)
  rw [rawExtensionRoute s t defs call pc count refs depth f h 35 fam (.inr (.inl rfl)) hd op,
    curveRoute t s h 35 pc count f fam (.inl rfl) op,if_pos rfl,WalkCurve.load,
    WalkCurve.byteWord _ _ _ _ _ bval,if_neg (by omega),FramedPolicy.ordinary _ _ _ _ _ _ _ fam (by decide)]
  change Option.Rel _ none (FramedPolicy.finish (ReleaseMachine.curve false host {st with code:=b::fields}))
  simp only [ReleaseMachine.curve,bind,StateT.bind,CSource.ReleaseEffects.choose_eq,ReleaseMachine.effects,ReleaseMachine.codeByte,
    pure,Option.bind_some,if_neg (by omega : ¬b.toNat=0),guard,if_neg (by omega : ¬b.toNat≤66)]
  exact .none

end RegScript.NanoBase.RawSpend
