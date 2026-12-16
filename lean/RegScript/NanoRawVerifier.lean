import RegScript.NanoRawReceipt
import RegScript.NanoWalkCurve
import RegScript.NanoWalkSite
import RegScript.NanoCryptoInit

namespace RegScript.NanoBase.RawSpend
open CandidateProbe PooledEntry

private abbrev work := WalkTransaction.width+WalkCurve.width
private def cache (t : TransactionFields.Shape) (p : PresentedFrame.Shape) :=
  (state t p work).inside (Product.left WalkTransaction.width WalkCurve.width)
private def curve (t : TransactionFields.Shape) (p : PresentedFrame.Shape) :=
  (state t p work).inside (Product.right WalkTransaction.width WalkCurve.width)

private def init (t : TransactionFields.Shape) (p : PresentedFrame.Shape) :=
  (WalkTransaction.initializeCache (cache t p)).seq (WalkCurve.init (curve t p))

/-- Initialize the signature cache and curve without enumerating their
physical bits. All other caller data survives on the same frame. -/
def cryptoFrame (t : TransactionFields.Shape) (p : PresentedFrame.Shape) := cryptoInit (cache t p) (curve t p)

theorem cryptoFrame_eq (t : TransactionFields.Shape) (p : PresentedFrame.Shape) (f : Frame (Machine t p work)) :
    run (init t p) f=some (cryptoFrame t p f) := cryptoInit_eq ..

private def handlers (t : TransactionFields.Shape) (p : PresentedFrame.Shape) : TapeWalk.Handlers (Machine t p work) :=
  let extra := storage t work
  let w := PresentedExecution.workspace extra
  let ports := PresentedExecution.ports p cells extra
  let src := witness t p work
  let code := fun pc bit => ports.source.pin (ports.code pc bit)
  let leaf := fun i bit => src.pin (PresentedFrame.leafPin p i bit)
  let annex := fun i bit => src.pin (PresentedFrame.annexPin p i bit)
  let word := fun row => (PresentedWalk.word p 64 cells w row).pin
  let length := word DirectoryMachine.mainSize
  let here := WalkSite.plan (PresentedWalk.pins p 64 cells w) (word DirectoryMachine.position) length
  let policy := WalkCurve.plan ports.store (curve t p) (by decide) ports.fee code (fun _ _ _ => WalkValue.fail)
  ⟨WalkTransaction.plan (s:=t) (ann:=p.annex) ports (cache t p) (transaction t p work) leaf annex
    (by decide) length here policy⟩

/-- One closed scalar program per public wire shape. Instructions, bank
declarations, byte offsets, signatures and hash results are all live
values in the original transaction and witness or derived inside it. -/
def program (t : TransactionFields.Shape) (p : PresentedFrame.Shape) :=
  assemble t p work (init t p) (handlers t p)

def spend (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :=
  let t := TransactionFields.shape tx
  let p := PresentedFrame.forWidth 34 stream item control annex
  presented tx idx stream item control annex ticks work (init t p) (handlers t p)

theorem spend_program (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :
    let t := TransactionFields.shape tx
    let p := PresentedFrame.forWidth 34 stream item control annex
    spend tx idx stream item control annex ticks = FinalReceipt.observe (run (program t p)
      ((FinalReceipt.input _).put (fun _ => false) (input tx idx stream item control annex ticks work))) := rfl

private def evaluate (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :=
  let t := TransactionFields.shape tx
  let p := PresentedFrame.forWidth 34 stream item control annex
  ((do
    let i ← tx.inputs[idx.toNat]?
    guard (i.spent.script.length=34)
    let f := input tx idx stream item control annex ticks work
    let g := cryptoFrame t p ((script t p work).put f (TransactionFields.scriptBits i.spent.script 34))
    let u ← PresentedExecution.evaluate p cells (storage t work) (handlers t p) g
    return observation (PresentedExecution.receipt p cells (storage t work)) u)).getD CSource.ReleasePublic.zero

@[csimp] private theorem spend_evaluate : spend=evaluate := by
  funext tx idx stream item control annex ticks
  unfold spend
  rw [presented_eq]
  simp only [evaluate,PresentedExecution.evaluate_eq,cryptoFrame_eq,bind,Option.bind_some]

/-- Public raw verifier. The witness's number of items determines its
input shape. The selected shape authenticates the actual marker bytes. -/
def verify (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) : Observation :=
  match witness with
  | [stream,item,control] => spend tx idx stream item control none ticks
  | [stream,item,control,annex] => spend tx idx stream item control (some annex) ticks
  | _ => CSource.ReleasePublic.zero

end RegScript.NanoBase.RawSpend
