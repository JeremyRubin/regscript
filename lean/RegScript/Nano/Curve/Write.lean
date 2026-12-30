import RegScript.Nano.Curve.Scratch
import RegScript.Nano.Mounted.Row
import RegScript.Nano.Program.FramedPolicy

set_option maxRecDepth 8192
namespace RegScript.NanoBase.RawSpend
open TransactionFields MountedTrace OperandFrame CandidateProbe ControlBranch

set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true
attribute [local irreducible] StoreFrame.size PresentedScan.cap PresentedScan.size RawSpend.cells MeteredCall.Size

theorem compareVerdict (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (refs os)
    (i : Input s (TransactionArm.extra (shape tx))) (ctx : i.context=Context tx idx)
    (g : Frame (TransactionArm.M (shape tx) s)) (st : ReleaseMachine.State) (held : holds i refs os g st)
    (empty : st.code = []) (dst : Nat) (v : Bool)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.extension s 64 cells (TransactionArm.span (shape tx))) ∧
      before slot (MountedSeed.store s (TransactionArm.extra (shape tx)))) :
    let t := shape tx
    let row := curveRow t s 0
    let out := row.put g (BankProgram.encodeValue 520 (ReleaseWords.predicate v))
    Option.Rel (holds i refs os) (eval (WalkCurve.checkVerdict (MountedSeed.store s (TransactionArm.extra t)) row dst v) out)
      (FramedPolicy.finish (ReleaseMachine.checkVerdict dst v st)) := by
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
  have done : FramedPolicy.finish (some ((),st)) = some st := by
    simp [FramedPolicy.finish,empty,guard]
  unfold WalkCurve.checkVerdict
  by_cases reg : dst < 14
  · rw [dif_pos reg, ReleaseMachine.register_verdict dst reg]
    let slot : Fin 15 := ⟨dst, by omega⟩
    let grid := MountedSeed.store s (TransactionArm.extra t)
    let source := grid.inside ((StoreFrame.store 64 cells).register slot)
    have get : valueOf source out = st.registers slot := by
      rw [valueOf, Layout.inside_get]
      exact changed.1.values.reg slot
    have size : (st.registers slot).length ≤ 520 := by
      have fit := held.1.fits
      simp only [StoreFrame.fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_const] at fit
      exact fit.1.2 slot
    rw [WalkEqual.finish_eq source row _ out _ _ get read size room (by
      intro f ran
      cases ran
      exact ⟨get, read⟩)]
    change Option.Rel _ (if st.registers slot = ReleaseWords.predicate v then some out else none) _
    split
    · change Option.Rel _ (some out) (FramedPolicy.finish (some ((),st)))
      rw [done]
      exact .some changed
    · exact .none
  · rw [dif_neg reg, ReleaseMachine.checkVerdict, if_neg reg]
    simp only [guard]
    split
    · change Option.Rel _ (some out) (FramedPolicy.finish (some ((),st)))
      rw [done]
      exact .some changed
    · exact .none

end RegScript.NanoBase.RawSpend
