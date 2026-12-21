import RegScript.Nano.Raw.Spend
import RegScript.Nano.Walk.CurveState
import RegScript.Nano.Walk.Transaction

set_option maxRecDepth 8192

namespace RegScript.NanoBase.RawSpend
open OperandFrame

private theorem keep (q : Layout k n) (w : Layout m n) (away : before q w) (f : Frame n) (v : Frame m) :
    q.get (w.put f v)=q.get f := by funext i; simp [Layout.put,Layout.get,away i]

private abbrev machineStore (t : TransactionFields.Shape) (p : PresentedFrame.Shape) (work : Nat) :=
  PresentedWalk.store p 64 cells (PresentedExecution.workspace (storage t work))

private theorem store_extension (t : TransactionFields.Shape) (p : PresentedFrame.Shape) (work : Nat) :
    before (machineStore t p work) (PresentedExecution.extension p cells (storage t work)) :=
  outside_embedding _ _ _ (before_symm _ _ (PresentedWalk.extension_store p 64 cells (PresentedExecution.workspace (storage t work))))

theorem selectedStore (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes)
    (ticks : UInt32) (work : Nat)
    (scriptBits : Frame (8*(PresentedFrame.forWidth 34 stream item control annex).candidate.script)) :
    let t := TransactionFields.shape tx
    let p := PresentedFrame.forWidth 34 stream item control annex
    let f := input tx idx stream item control annex ticks work
    (machineStore t p work).get ((script t p work).put f scriptBits)=(fun _ => false) := by
  let t := TransactionFields.shape tx
  let p := PresentedFrame.forWidth 34 stream item control annex
  let st := machineStore t p work
  let sc := PresentedWalk.scanned p 64 cells (PresentedExecution.workspace (storage t work))
  have other : before st sc := before_symm _ _ (PresentedWalk.scanned_store p 64 cells (PresentedExecution.workspace (storage t work)))
  have txOff : before st (transaction t p work) := outside_embedding _ _ _ (store_extension t p work)
  have wireOff : before st (script t p work) := outside_embedding _ _ _ (outside_embedding _ _ _ other)
  change st.get ((script t p work).put (input tx idx stream item control annex ticks work) scriptBits)=_
  exact (keep _ _ wireOff _ scriptBits).trans ((keep _ _ txOff _ _).trans (keep _ _ other _ _))

/-- Both public curve context initializers are confined to their reserved
scratch. The persistent operand store retains its all-clear occupancy. -/
theorem initializeStore (t : TransactionFields.Shape) (p : PresentedFrame.Shape)
    (f : Frame (Machine t p (WalkTransaction.width+WalkCurve.width))) :
    let w := WalkTransaction.width+WalkCurve.width
    let cache := (state t p w).inside (Product.left WalkTransaction.width WalkCurve.width)
    let curve := (state t p w).inside (Product.right WalkTransaction.width WalkCurve.width)
    ∃ g, run ((WalkTransaction.initializeCache cache).seq (WalkCurve.init curve)) f=some g ∧
      (PresentedWalk.scanned p 64 cells (PresentedExecution.workspace (storage t w))).get g=
        (PresentedWalk.scanned p 64 cells (PresentedExecution.workspace (storage t w))).get f ∧
      (machineStore t p w).get g=(machineStore t p w).get f := by
  let w := WalkTransaction.width+WalkCurve.width
  let st := machineStore t p w
  let sc := PresentedWalk.scanned p 64 cells (PresentedExecution.workspace (storage t w))
  let pool := state t p w
  let cache := pool.inside (Product.left WalkTransaction.width WalkCurve.width)
  let curve := pool.inside (Product.right WalkTransaction.width WalkCurve.width)
  let data := cache.inside (Product.left WalkTransaction.stateWidth WalkSha.width)
  have poolOff : before st pool := outside_embedding _ _ _ (store_extension t p w)
  have scOff : before sc pool := outside_embedding _ _ _ (outside_embedding _ _ _
    (PresentedWalk.scanned_extension p 64 cells (PresentedExecution.workspace (storage t w))))
  have unchanged {k : Nat} (q : Layout k _) (off : before q pool) :
      ∀ x y, q.get ((WalkCurve.mode curve).put (data.put f x) y)=q.get f := by
    intro x y
    have cacheOff : before q data := outside_embedding _ _ _ (outside_embedding _ _ _ off)
    have curveOff : before q (WalkCurve.mode curve) := outside_embedding _ _ _ (outside_embedding _ _ _ off)
    exact (keep _ _ curveOff _ _).trans (keep _ _ cacheOff _ _)
  change ∃ g, (run (WalkTransaction.initializeCache cache) f).bind (run (WalkCurve.init curve))=some g ∧
    sc.get g=sc.get f ∧ st.get g=st.get f
  rw [WalkTransaction.initializeCache,Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some,WalkCurve.init_eq]
  exact ⟨_,rfl,unchanged sc scOff _ _,unchanged st poolOff _ _⟩

end RegScript.NanoBase.RawSpend
