import RegScript.Nano.Transaction.Trace

set_option maxRecDepth 8192
namespace RegScript.NanoBase.RawSpend.TransactionArm
open TransactionFields CandidateProbe OperandFrame ControlBranch

abbrev work := WalkTransaction.width+WalkCurve.width
abbrev extra (t : Shape) := storage t work
abbrev span (t : Shape) := PresentedExecution.workspace (extra t)
abbrev M (t : Shape) (s : PresentedFrame.Shape) := Machine t s work

def caller (t : Shape) : Layout (extra t) (span t) := Product.right _ (extra t)
def raw (t : Shape) := (caller t).inside (txRegion t)
def cache (t : Shape) := (caller t).inside (cacheRegion t)
def mounted (t : Shape) (s : PresentedFrame.Shape) := PresentedWalk.extension s 64 cells (span t)
def ports (t : Shape) (s : PresentedFrame.Shape) := PresentedExecution.ports s cells (extra t)
def word (t : Shape) (s : PresentedFrame.Shape) (row : DirectoryMachine.Row) := (PresentedWalk.word s 64 cells (span t) row).pin
def here (t : Shape) (s : PresentedFrame.Shape) := WalkSite.plan (PresentedWalk.pins s 64 cells (span t))
  (word t s DirectoryMachine.position) (word t s DirectoryMachine.mainSize)
def leaf (t : Shape) (s : PresentedFrame.Shape) (i : Fin 32) (bit : Fin 8) :=
  (witness t s work).pin (PresentedFrame.leafPin s i bit)
def annex (t : Shape) (s : PresentedFrame.Shape) (i : Fin (s.annex.getD 0)) (bit : Fin 8) :=
  (witness t s work).pin (PresentedFrame.annexPin s i bit)
def next (t : Shape) (s : PresentedFrame.Shape) :=
  let p := ports t s
  let c := (PresentedExecution.extension s cells (extra t)).inside (curveRegion t)
  WalkCurve.plan p.store c (by decide) p.fee (fun pc bit => p.source.pin (p.code pc bit)) (fun _ _ _ => WalkValue.fail)

theorem association (t : Shape) (s : PresentedFrame.Shape) :
    (PresentedExecution.extension s cells (extra t)).inside (cacheRegion t)=(mounted t s).inside (cache t) :=
  Layout.inside_assoc _ _ _

theorem rawAssociation (t : Shape) (s : PresentedFrame.Shape) :
    transaction t s work=(mounted t s).inside (raw t) := Layout.inside_assoc _ _ _

theorem separate (t : Shape) : before (raw t) (cache t) := embedding_before _ _ _ (txBeforeCache t)

/-- This is the actual deployment, with uniform transaction, cache and
authenticated-witness pin layouts for every signature-related family. -/
theorem selected (t : Shape) (s : PresentedFrame.Shape) (h : UInt8) (pc len : Nat) :
    ((handlers t s).ordinary h pc len)=WalkTransaction.plan (s:=t) (ann:=s.annex) (ports t s)
      ((mounted t s).inside (cache t)) ((mounted t s).inside (raw t)) (leaf t s) (annex t s) (by decide)
      (word t s DirectoryMachine.mainSize) (here t s) (next t s) h pc len := by
  let ext := PresentedExecution.extension s cells (extra t)
  let state := ext.inside (cryptoRegion t)
  let low := Product.left WalkTransaction.width WalkCurve.width
  let high := Product.right WalkTransaction.width WalkCurve.width
  let p := ports t s
  have site : state.inside low=(mounted t s).inside (cache t) := (Layout.inside_assoc _ _ _).trans (association t s)
  have curve : state.inside high=ext.inside (curveRegion t) := Layout.inside_assoc _ _ _
  change WalkTransaction.plan (s:=t) (ann:=s.annex) p (state.inside low) (transaction t s work) (leaf t s) (annex t s)
    (by decide) (word t s DirectoryMachine.mainSize) (here t s)
    (WalkCurve.plan p.store (state.inside high) (by decide) p.fee (fun pc bit => p.source.pin (p.code pc bit)) (fun _ _ _ => WalkValue.fail)) h pc len=_
  rw [site,curve,rawAssociation];rfl

theorem scanByte (s : PresentedFrame.Shape) (cs extra pc : Nat)
    (f : Frame (PresentedExecution.Machine s cs extra)) :
    let p := PresentedExecution.ports s cs extra
    octet (p.source.get f) (p.code pc)=octet f ((PresentedWalk.pins s 64 cs (PresentedExecution.workspace extra)).bytes pc) := rfl

theorem rawInput (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (f : Frame (M (shape tx) s))
    (cache_ curve_) (ctx : Context tx idx ((PresentedExecution.extension s cells (extra (shape tx))).get f) cache_ curve_) :
    ((mounted (shape tx) s).inside (raw (shape tx))).get f=encode tx idx := by
  rw [←rawAssociation];exact ctx.1

theorem selectedCache (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (f : Frame (M (shape tx) s))
    (cache_ curve_) (ctx : Context tx idx ((PresentedExecution.extension s cells (extra (shape tx))).get f) cache_ curve_) :
    WalkTransaction.cacheAt ((mounted (shape tx) s).inside (cache (shape tx))) f=cache_ := by
  rw [←association];exact (embeddedCache _ _ _).trans ctx.2.1

end RegScript.NanoBase.RawSpend.TransactionArm
