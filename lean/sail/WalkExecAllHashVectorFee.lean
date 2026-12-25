import WalkExecAllHashVectorInvoke
import ExecHashFee
import ExecHashLength

/-! The final size check measures expanded inputs. Only a funded vector
  of at most 1024 bytes reaches the external digest entry point. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}
  {b : UInt8} {slot len : Nat}

variable {svc : Link.Services} {width : Nat}

def vectorFee (parts : List Bytes) (st : State) :=
  let n := parts.flatten.length
  let cost := VM.blocks n + VM.units parts.length
  if n ≤ 1024 then
    if cost ≤ st.remaining then some (parts, {st with remaining := st.remaining-cost}) else none
  else none

theorem BaseHandler.chargeVector
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) start)
    (length : LengthCode (loadLinked e.text 0) start)
    (fee : FeeCode (loadLinked e.text 0) start)
    (code : VectorCallCode (loadLinked e.text 0) start writer)
    (services : InstalledServices e svc)
    (caller : SliceCaller e v (e.start+356) b m)
    (abi : BaseArgs e.v v e.start b)
    (slots : HashSlots e v u 32)
    (current : SegmentState e u lengths storage k pos rest st m a work calls cursor parts)
    (size : readLE m 1 (HashOp.base v+1192) = width)
    (active : HashOp.Active e.domain v w (e.start+356) m)
    (ok : w 10 = 1) (count : readLE m 8 (u 13) = parts.length)
    (hit : Link.AtPC e.text e.domain s fuel (start+43) w m) :
    VectorResult e svc s lengths storage k pos rest b start width calls cursor
      (vectorFee parts st) := by
  have image := handler.move.image
  have spans := current.table
  rw [slots.dest] at count
  rw [slots.buffer] at spans
  have total := length.measure layout image hit active ok count current.bound spans
  unfold vectorFee
  dsimp only
  by_cases small : parts.flatten.length ≤ 1024
  · rw [if_pos small] at total ⊢
    obtain ⟨_, _, next, n, actual, price⟩ := total
    have pointer : readLE m 8 (v 10+8) = readLE e.initial 8 (e.v 10+8) := by
      rw [abi.machine]
      exact read_same _ _ fun i lo hi => current.ready.metadata.pointer i (.inl ⟨lo, hi⟩)
    have budget := current.ready.state.budget
    have charged := fee.charge layout image price next (handler.machine abi budget)
      n actual small current.bound pointer
    rw [budget.balance.symm.trans current.ready.words.remaining] at charged
    let cost := VM.blocks parts.flatten.length + VM.units parts.length
    by_cases enough : cost ≤ st.remaining
    · rw [if_pos enough]
      rw [if_neg (Nat.not_lt_of_le enough)] at charged
      obtain ⟨t, frame, machine, dst, ptr, num, blocks, call⟩ := charged
      have paid := current.debit handler slots.toSegmentArgs enough
      have same : receipt u m (bodyCost work cost) = receipt v m (bodyCost work cost) := by
        unfold receipt
        rw [slots.machine, abi.machine]
      rw [same] at paid
      have entry := handler.ctrl.entry
      have := abi.machine
      have meter : MeterWrites e.v (receipt v m (bodyCost work cost)) m :=
        fun i away => receipt_outside _ _ _ _ (by omega)
      have saved := caller.keep (meter.spills entry)
      have retained : readLE (receipt v m (bodyCost work cost)) 1 (HashOp.base v+1192) =
          width := by
        have := active.stack.top
        have := abi.sp
        exact (read_same _ _ fun i lo hi => meter.stack entry i (by omega)).trans size
      exact handler.vectorInvoke code services saved abi slots paid retained frame machine dst
        ptr num blocks call
    rw [if_neg enough]
    rw [if_pos (Nat.lt_of_not_ge enough)] at charged
    exact handler.hashReject caller current.ready.kept charged
  rw [if_neg small] at total ⊢
  exact handler.hashReject caller current.ready.kept total

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
