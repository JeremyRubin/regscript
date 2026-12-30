import RegScript.Nano.Curve.Write
import RegScript.Nano.Hashing.SchnorrMode
import RegScript.Nano.Hashing.SchnorrSource
import RegScript.Nano.Stack.StackStages

set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option allowUnsafeReducibility true
namespace RegScript.NanoBase.RawSpend
open TransactionFields MountedTrace OperandFrame CandidateProbe ControlBranch TapeWalk

attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells

private abbrev extra := TransactionArm.extra
private abbrev span := TransactionArm.span

/-- Once all three operands have been captured, the stored domain,
actual counters and expectation determine the whole release step. -/
theorem checkCurve (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (refs os)
    (i : Input s (extra (shape tx))) (ctx : i.context=Context tx idx)
    (f : Frame (TransactionArm.M (shape tx) s)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (host : ReleaseMachine.Host) (real : ∀ d pk sig msg,host.schnorr d pk sig msg=some (VM.Schnorr.verify Hash.sha256 d pk sig msg))
    (empty : st.code = []) (dst : Nat) (pk sig msg : Bytes) (a : valueOf (curveRow (shape tx) s 0) f=pk)
    (b : valueOf (curveRow (shape tx) s 1) f=sig) (c : valueOf (curveRow (shape tx) s 2) f=msg)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.extension s 64 cells (span (shape tx))) ∧
      before slot (MountedSeed.store s (extra (shape tx)))) (safe : BorrowedSafe i) :
    let t := shape tx
    let p := TransactionArm.ports t s
    Option.Rel (holds i refs os) (eval (WalkCurve.selected p.store (curveState t s) (by decide) p.fee dst) f)
      (WalkCurve.checkResult host dst st pk sig msg) := by
  dsimp only
  let t := shape tx;let p := TransactionArm.ports t s
  let curve := curveState t s;let row := curveRow t s
  let w := (VM.schnorrParams st.curve).1;let cost := (VM.schnorrParams st.curve).2
  have stored := selectedCurve tx idx s f _ _ (ctx ▸ old.1.context)
  obtain ⟨sh,fields,fit,bound,selected,arm⟩ := WalkCurve.selectedDomain p.store curve (by decide) p.fee dst f st.curve stored
  rw [arm]
  have fixed (g) (ran : run (p.fee cost) f=some g) := MeterViews.stable s 64 cells (span t) cost 0 f g ((costBody s 64 cells (span t) cost f).symm.trans ran)
  have same (g) (ran : run (p.fee cost) f=some g) (arg : Fin 3) : valueOf (row arg) g=valueOf (row arg) f :=
    congrArg (BankProgram.decodeRow 520) (rowAfterFee t s arg f g (fixed g ran))
  rw [WalkCurve.verified _ _ _ _ _ _ _ _ _ _ _ (by
    intro g ran sized
    exact ⟨(congrArg List.length (same g ran 0)).trans sized.1,(congrArg List.length (same g ran 1)).trans sized.2.1,
      (congrArg List.length (same g ran 2)).trans sized.2.2⟩)]
  change Option.Rel _ (if (valueOf (row 0) f).length=w ∧ (valueOf (row 1) f).length=2*w ∧ (valueOf (row 2) f).length=32 then _ else none)
    (if pk.length=w ∧ sig.length=2*w ∧ msg.length=32 then _ else none)
  change valueOf (row 0) f=pk at a
  change valueOf (row 1) f=sig at b
  change valueOf (row 2) f=msg at c
  rw [a,b,c]
  by_cases dims : pk.length=w ∧ sig.length=2*w ∧ msg.length=32
  · rw [if_pos dims,if_pos dims]
    have charge := charge i safe refs os f st old cost 0 bound
    change Option.Rel _ ((run (PresentedWalk.cost s 64 cells (span t) cost 0) f).bind _) ((WalkMeter.chargeState st cost 0).bind _)
    rw [costBody];apply thenStep charge
    intro g paid ran charged held
    have body : run (p.fee cost) f=some g := (costBody s 64 cells (span t) cost f).trans ran
    have dom := selected g (curveAfterFee t s f g (fixed g body))
    have af : valueOf (WalkCurve.argument curve 0) g=pk := (same g body 0).trans a
    have bf : valueOf (WalkCurve.argument curve 1) g=sig := (same g body 1).trans b
    have cf : valueOf (WalkCurve.argument curve 2) g=msg := (same g body 2).trans c
    rw [dom,af,bf,cf,real,Option.bind_some]
    have code : paid.code = [] := by
      unfold WalkMeter.chargeState at charged
      split at charged <;> cases charged
      exact empty
    exact compareVerdict s tx idx refs os i ctx g paid held.1 code dst _ borrow
  · rw [if_neg dims,if_neg dims];exact .none

end RegScript.NanoBase.RawSpend
