import WalkExecAllStreamMemory

/-! The policy writer receives the charged state with exactly the
  consumed bytes removed, for both register writes and bank pushes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable {kind : UInt8} {n : Nat}
  (op : StreamOp e lengths storage k pos b kind rest st a work calls cursor w t m)

include op

/-- Replay the fee on the pre-read RAM, then advance the cursor.
    StreamStores justifies that order for both load instructions. -/
theorem StreamOp.finish
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (kind::rest)
      st s a h work calls cursor w)
    (write : StepWriter e lengths storage writer)
    (enough : cost ≤ (dispatchState st).remaining)
    (ok : n ≤ st.stream.length)
    (stores : StreamStores t z (receipt t m (bodyCost (Batch.unitCost work) cost)))
    (advance : readLE z 8 (t 10+56) = cursor+n)
    (arg : PolicyOp.Move.Write e.domain t u (e.start+357) policy z ptr xs)
    (regs : ∀ i, u i < 2^64) (hit : Link.AtPC e.text e.domain s fuel writer u z)
    (source : WriterSource e u ptr xs) (fits : xs.length ≤ 520) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (writeValue {dispatchState st with
        stream := st.stream.drop n
        remaining := (dispatchState st).remaining-cost} b xs)
      (e.live (invariant e (Cells e lengths storage)) k (pos+2) rest) := by
  have entry := handler.ctrl.entry
  obtain ⟨_, read, state⟩ := policyMeter (next := bodyCost (Batch.unitCost work) cost) entry
    op.machine (h := m) (fun _ _ => rfl) op.read op.ready.state
  have charged := paid.writeState (args := [kind]) (rest := rest) entry handler.space handler.arena
    enough read state
  have := op.sp
  have := arg.stack.top
  have := arg.sp
  rw [op.machine] at advance
  have ready := charged.consume entry handler.space handler.arena handler.origin (n := n) ok
    (fun i area pos => stores i (by omega) (by rw [op.machine]; exact pos)) advance
  have abi : WriteCall e s u z writer (policy+700) (b.toNat%16) ptr xs :=
    ⟨regs, arg.link, arg.machine.trans op.machine, arg.dest.trans op.dst,
      arg.ptr, arg.len, arg.value, _, hit⟩
  apply WriteOutcome.finish (write ready abi (by omega) source fits) handler.control entry
  intro back mem status result spills low
  obtain ⟨_, _, preserved, value, next⟩ := result
  apply (op.caller.keep (op.spills entry stores.changes)).packedPolicyStatus
    handler.control.effect spills
  exact handler.move.move.handler.finish handler.move.move.entry.toLayout handler.move.image next
    (arg.toFrame.keep preserved (fun i lo hi => low i (by omega) (by omega))) value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
