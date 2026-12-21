import RegScript.Nano.Curve.Context
import RegScript.Nano.Curve.Load
import RegScript.Nano.Transaction.Route
import RegScript.Nano.Mounted.Depth

set_option maxRecDepth 8192
namespace RegScript.NanoBase.RawSpend
open TransactionFields MountedTrace OperandFrame CandidateProbe ControlBranch TapeWalk

/-- The raw public dispatch selects the curve installation/verification
plan through the transaction and ordinary dispatchers. -/
theorem curveRoute (t : Shape) (s : PresentedFrame.Shape) (h k : UInt8) (pc count : Nat)
    (f : Frame (TransactionArm.M t s)) (fam : h.toNat/16=11) (op : k=35 ∨ k=36)
    (sel : octet f ((ports s (TransactionArm.extra t)).bytes (pc+1))=k) :
    let p := TransactionArm.ports t s
    let t' := curveState t s
    let code := (ports s (TransactionArm.extra t)).bytes
    eval ((handlers t s).ordinary h pc count) f=
      if k=35 then eval (WalkCurve.load t' p.fee code pc count) f else
      if count=5 then eval (WalkCurve.signature p.store t' (by decide) p.fee code (h.toNat%16) pc) f else none := by
  dsimp only
  rw [TransactionArm.selected]
  rw [WalkTransaction.plan,if_neg (by omega),if_pos fam]
  change eval (.word ((ports s (TransactionArm.extra t)).bytes (pc+1)) 255 _) f=_
  rw [WalkCurve.byteWord _ _ _ _ _ sel,if_pos (by have := k.toNat_lt;omega)]
  rcases op with rfl|rfl
  · change eval (TransactionArm.next t s h pc count) f=_
    rw [TransactionArm.next,WalkCurve.plan,if_pos fam]
    change eval (.word ((ports s (TransactionArm.extra t)).bytes (pc+1)) 255 _) f=_
    rw [WalkCurve.byteWord _ _ _ _ _ sel,if_pos (by decide)];rfl
  · change eval (TransactionArm.next t s h pc count) f=_
    rw [TransactionArm.next,WalkCurve.plan,if_pos fam]
    change eval (.word ((ports s (TransactionArm.extra t)).bytes (pc+1)) 255 _) f=_
    rw [WalkCurve.byteWord _ _ _ _ _ sel,if_pos (by decide)]
    by_cases wide : count=5 <;> simp only [show (36:UInt8).toNat=36 from rfl,if_neg (by decide : ¬36=35),wide] <;>rfl

theorem namedCurveAtom (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (refs os)
    (i : Input s (TransactionArm.extra (shape tx))) (ctx : i.context=Context tx idx)
    (f : Frame (TransactionArm.M (shape tx) s)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (host : ReleaseMachine.Host) (h : UInt8) (id : Fin 2) (pc len count depth offset : Nat)
    (defs : Bool) (call : Call (TransactionArm.M (shape tx) s)) (fam : h.toNat/16=11)
    (token : reader i pc len refs.length=.atom count (.ordinary h [35,0,id.val.toUInt8]))
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.extension s 64 cells (TransactionArm.span (shape tx)))) :
    let t := shape tx
    let ext := TransactionArm.extra t
    let arm := PresentedWalk.arms s 64 cells (TransactionArm.span t) (by decide) (PresentedExecution.handlers s cells ext (handlers t s))
    Option.Rel (holds i refs os) (eval (atom (ports s ext) arm defs call pc count refs depth) f)
      (ReleaseMachine.ordinary host os offset h [35,0,id.val.toUInt8] st) := by
  dsimp only;let t := shape tx;let extra := TransactionArm.extra t
  obtain ⟨width,bytes⟩ := ordinaryPins i refs os f st old token
  have head_ : octet f ((ports s extra).bytes pc)=h := by simpa using bytes 0 (by simp)
  have op : octet f ((ports s extra).bytes (pc+1))=35 := bytes 1 (by simp)
  have zero : octet f ((ports s extra).bytes (pc+2))=0 := bytes 2 (by simp)
  have dom : octet f ((ports s extra).bytes (pc+3))=id.val.toUInt8 := bytes 3 (by simp)
  rw [rawExtensionRoute s t defs call pc count refs depth f h 35 fam (.inr (.inl rfl)) head_ op,
    curveRoute t s h 35 pc count f fam (.inl rfl) op,if_pos rfl,show count=4 from width,
    WalkCurve.namedLoad _ _ _ _ _ _ zero dom,WalkCurve.namedSource _ _ _ _ _ _ fam]
  apply Option.Rel.some
  exact curveChange s tx idx refs os f _ {st with code:=[]} (.named id) i ctx (framedCode i refs os f st old [])
    (WalkCurve.putNamed ..) (fun j off => by change (curveState t s).localPin j=none at off;simp [WalkCurve.mode,Layout.put,Layout.inside,off]) borrow

end RegScript.NanoBase.RawSpend
