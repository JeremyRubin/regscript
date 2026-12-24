import RegScript.Nano.Curve.Scratch
import RegScript.Nano.Mounted.Row

set_option maxRecDepth 8192
namespace RegScript.NanoBase.RawSpend
open TransactionFields MountedTrace OperandFrame CandidateProbe ControlBranch

theorem writeVerdict (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (refs os)
    (i : Input s (TransactionArm.extra (shape tx))) (ctx : i.context=Context tx idx)
    (g : Frame (TransactionArm.M (shape tx) s)) (st : ReleaseMachine.State) (held : holds i refs os g st)
    (dst : Nat) (v : Bool)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.extension s 64 cells (TransactionArm.span (shape tx))) ∧
      before slot (MountedSeed.store s (TransactionArm.extra (shape tx)))) :
    let t := shape tx
    let row := curveRow t s 0
    let out := row.put g (BankProgram.encodeValue 520 (ReleaseWords.predicate v))
    Option.Rel (holds i refs os) (eval (WalkValue.write (MountedSeed.store s (TransactionArm.extra t)) row (by decide) dst) out)
      ((ReleaseMachine.write dst (ReleaseWords.predicate v) st).map Prod.snd) := by
  dsimp only
  let t := shape tx;let row := curveRow t s 0
  let out := row.put g (BankProgram.encodeValue 520 (ReleaseWords.predicate v))
  have room : (ReleaseWords.predicate v).length≤520 := by cases v <;>decide
  have read : valueOf row out=ReleaseWords.predicate v := by
    change BankProgram.decodeRow 520 (row.get (row.put g _))=_
    rw [Layout.get_put];exact BankProgram.decode_encode 520 _ room room
  have fixed (j) (off : row.localPin j=none) : out j=g j := by simp [out,Layout.put,off]
  have old : Context tx idx ((PresentedExecution.extension s cells (TransactionArm.extra t)).get g) st.cache st.curve := ctx ▸ held.1.context
  have active := scratchContext s tx idx 0 g out st.cache st.curve old fixed
  have changed := curveChange s tx idx refs os g out st st.curve i ctx held (selectedCurve tx idx s out _ _ active)
    (fun j off => fixed _ (by change (curveState t s).localPin j=none at off;simp [row,curveRow,WalkCurve.argument,Layout.inside,off]))
    (fun l hit => (borrow l hit).1)
  have apart := beforeCurveRow t s 0 _ (before_symm _ _ (PresentedWalk.extension_store s 64 cells (TransactionArm.span t)))
  exact writeRow i refs os out st row (before_symm _ _ apart) changed dst (ReleaseWords.predicate v) read room (fun l hit => (borrow l hit).2)

end RegScript.NanoBase.RawSpend
