import RegScript.Nano.Mounted.Input
import RegScript.Nano.Transaction.Witness

set_option maxRecDepth 8192

namespace RegScript.NanoBase.RawSpend
open OperandFrame TransactionFields

private abbrev kernel (t : TransactionFields.Shape) (p : PresentedFrame.Shape) (work : Nat) :=
  PresentedWalk.scanned p 64 cells (PresentedExecution.workspace (storage t work))

private theorem keep (q : Layout k n) (w : Layout m n) (away : before q w) (f : Frame n) (v : Frame m) :
    q.get (w.put f v)=q.get f := by funext i; simp [Layout.put,Layout.get,away i]

private theorem patch (args : Layout ((n+d)+32) a) (admit : Layout a s) (slot : Layout k n)
    (f : Frame n) (x : Frame k) (ticks : Frame 32) :
    ((admit.inside ((args.inside (Product.left (n+d) 32)).inside (Product.left n d))).inside slot).put
      (admit.put (fun _ => false) (args.put (fun _ => false) (Product.pack (Product.pack f (fun _ : Fin d => false)) ticks))) x =
    admit.put (fun _ => false) (args.put (fun _ => false) (Product.pack (Product.pack (slot.put f x) (fun _ : Fin d => false)) ticks)) := by
  simp only [Layout.inside_put,Layout.inside_get,Layout.get_put,Layout.put_put,Product.left_get,Product.left_put]

private theorem scanPatch (p : PresentedFrame.Shape) (slot : Layout k (PresentedFrame.size p))
    (old : Frame (PresentedFrame.size p)) (x : Frame k) (ticks : UInt32) :
    ((PresentedScan.authenticated p).inside slot).put (PresentedScan.fromFrame p old ticks) x =
      PresentedScan.fromFrame p (slot.put old x) ticks := patch _ _ slot old x _

private theorem through (sc : Layout n m) (src : Layout v n) (p : Layout k v) (f : Frame m) (x : Frame k) :
    sc.get (((sc.inside src).inside p).put f x)=(src.inside p).put (sc.get f) x := by
  simp only [Layout.inside_put,Layout.inside_get,Layout.get_put]

/-- Loading the selected transaction script changes precisely its live
region in the original witness, including on compressed candidates. -/
theorem selectedScan (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes)
    (ticks : UInt32) (work : Nat) (slots : Frame (8*(PresentedFrame.forWidth 34 stream item control annex).candidate.script)) :
    let t := TransactionFields.shape tx
    let p := PresentedFrame.forWidth 34 stream item control annex
    let f := input tx idx stream item control annex ticks work
    (kernel t p work).get ((script t p work).put f slots)=PresentedScan.fromFrame p
      (PresentedFrame.inputWith 34 slots stream item control annex) ticks := by
  let t := TransactionFields.shape tx
  let p := PresentedFrame.forWidth 34 stream item control annex
  let sc := kernel t p work
  let src := PresentedScan.authenticated p
  let raw := input tx idx stream item control annex ticks work
  let old : Frame (PresentedFrame.size p) := PresentedFrame.inputWith 34 (fun _ => false) stream item control annex
  have dataOff : before sc (transaction t p work) := outside_embedding _ _ _
    (outside_embedding _ _ _ (PresentedWalk.scanned_extension p 64 cells (PresentedExecution.workspace (storage t work))))
  have inputRead : sc.get raw=PresentedScan.fromFrame p old ticks :=
    (keep _ _ dataOff _ _).trans (Layout.get_put ..)
  have view := through sc src (spent p) raw slots
  have changed := congrArg (fun v => (src.inside (spent p)).put v slots) inputRead
  have updates := scanPatch p (spent p) old slots ticks
  exact (view.trans (changed.trans updates)).trans (congrArg (fun v => PresentedScan.fromFrame p v ticks) (TransactionEntry.fill 34 stream item control annex _ slots))

/-- Convert a fixed-width spent-script presentation to the source
presentation at its actual width. All witness data is preserved. -/
theorem actual (script stream item control : Bytes) (annex : Option Bytes) (n : Nat) (width : script.length=n) (ticks : UInt32) :
    cast (congrArg (fun w => Frame (PresentedScan.size (PresentedFrame.forWidth w stream item control annex))) width.symm)
      (PresentedScan.fromFrame (PresentedFrame.forWidth n stream item control annex)
        (PresentedFrame.inputWith n (scriptBits script n) stream item control annex) ticks) =
      PresentedScan.input script stream item control annex ticks := by
  subst n
  have same := congrArg (fun b => PresentedFrame.inputWith script.length b stream item control annex) (TransactionEntry.scriptPins script)
  exact congrArg (fun v => PresentedScan.fromFrame (PresentedFrame.shape script stream item control annex) v ticks) same

/-- Run the real lookup and initialize both crypto contexts. The selected
witness view and all-clear operand store hold on the same output frame. -/
theorem original (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes)
    (ticks : UInt32) (i : Host.Input) (selected : tx.inputs[idx.toNat]?=some i) (width : i.spent.script.length=34) :
    let t := TransactionFields.shape tx
    let p := PresentedFrame.forWidth 34 stream item control annex
    let w := WalkTransaction.width+WalkCurve.width
    let f := input tx idx stream item control annex ticks w
    let cache := (state t p w).inside (Product.left WalkTransaction.width WalkCurve.width)
    let curve := (state t p w).inside (Product.right WalkTransaction.width WalkCurve.width)
    let init := (WalkTransaction.initializeCache cache).seq (WalkCurve.init curve)
    ∃ g, run ((load t p w).seq init) f=some g ∧
      (kernel t p w).get g=PresentedScan.fromFrame p (PresentedFrame.inputWith 34 (scriptBits i.spent.script 34) stream item control annex) ticks ∧
      (PresentedWalk.store p 64 cells (PresentedExecution.workspace (storage t w))).get g=(fun _ => false) := by
  let t := TransactionFields.shape tx
  let p := PresentedFrame.forWidth 34 stream item control annex
  let w := WalkTransaction.width+WalkCurve.width
  let f := input tx idx stream item control annex ticks w
  let slots := scriptBits i.spent.script 34
  let picked := (script t p w).put f slots
  have loaded : run (load t p w) f=some picked := by
    have eq := load_eq tx idx stream item control annex ticks w
    have valid : (guard (i.spent.script.length=34) : Option Unit)=some () := by simp [guard,width]
    rw [selected] at eq;simpa only [valid,Option.bind_some,bind,pure] using eq
  obtain ⟨g,done_,kept,values⟩ := initializeStore t p picked
  refine ⟨g,?_,kept.trans (selectedScan tx idx stream item control annex ticks w slots),
    values.trans (selectedStore tx idx stream item control annex ticks w slots)⟩
  change (run (load t p w) f).bind _=some g
  rw [loaded,Option.bind_some];exact done_

end RegScript.NanoBase.RawSpend
