import RegScript.NanoRawSpend

namespace RegScript.NanoBase.RawSpend
open CandidateProbe PooledEntry

private def observation (p : FinalReceipt.Ports n) (f : Frame n) :=
  FinalReceipt.observation (bits (fun i => f (p.entry i))) (bits (fun i => f (p.counters i))) (f p.overflow)

private theorem publish (a b c : Body n) (p : FinalReceipt.Ports n) (f : Frame n) :
    FinalReceipt.observe (run (FinalReceipt.close (a.seq (b.seq c)) p) ((FinalReceipt.input n).put (fun _ => false) f)) =
      (((run a f).bind (fun g => (run b g).bind (run c))).map (observation p)).getD CSource.ReleasePublic.zero := by
  rw [FinalReceipt.close_eq,Layout.get_put]
  rfl

private theorem selected {α β γ δ ε : Type} (pick : Option α) (good : α → Option Unit)
    (fill : α → β) (a : β → Option γ) (b : γ → Option δ) (see : δ → ε) :
    (((do let i ← pick; let _ ← good i; pure (fill i)).bind (fun f => (a f).bind b)).map see) =
      (do let i ← pick; let _ ← good i; let x ← a (fill i); let y ← b x; pure (see y)) := by
  simp only [Option.map_eq_bind,bind,pure,Option.bind_assoc,Option.bind_some,Function.comp_def]

/-- Observe all 161 receipt pins after running from the original input
transaction and witness. The shape fixes only wire allocation. -/
def presented (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes)
    (ticks : UInt32) (work : Nat)
    (init : Body (Machine (TransactionFields.shape tx) (PresentedFrame.forWidth 34 stream item control annex) work))
    (arms : TapeWalk.Handlers (Machine (TransactionFields.shape tx) (PresentedFrame.forWidth 34 stream item control annex) work)) :=
  let t := TransactionFields.shape tx
  let p := PresentedFrame.forWidth 34 stream item control annex
  let raw := input tx idx stream item control annex ticks work
  FinalReceipt.observe (run (assemble t p work init arms) ((FinalReceipt.input _).put (fun _ => false) raw))

/-- The script index and width are checked before any opcode arm can run.
Rejection at any later stage returns the same public zero receipt. -/
theorem presented_eq (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes)
    (ticks : UInt32) (work : Nat)
    (init : Body (Machine (TransactionFields.shape tx) (PresentedFrame.forWidth 34 stream item control annex) work))
    (arms : TapeWalk.Handlers (Machine (TransactionFields.shape tx) (PresentedFrame.forWidth 34 stream item control annex) work)) :
    let t := TransactionFields.shape tx
    let p := PresentedFrame.forWidth 34 stream item control annex
    let f := input tx idx stream item control annex ticks work
    presented tx idx stream item control annex ticks work init arms = ((do
      let i ← tx.inputs[idx.toNat]?
      guard (i.spent.script.length=34)
      let g ← run init ((script t p work).put f (TransactionFields.scriptBits i.spent.script 34))
      let u ← run (PresentedExecution.execute p cells (storage t work) arms) g
      return observation (PresentedExecution.receipt p cells (storage t work)) u)).getD CSource.ReleasePublic.zero := by
  dsimp only
  unfold presented assemble
  rw [publish,load_eq]
  exact congrArg (fun o => o.getD CSource.ReleasePublic.zero) (selected _ _ _ _ _ _)

end RegScript.NanoBase.RawSpend
