import RegScript.ReleaseHashFields
import WalkExecAllHashSegments
import ExecHashVectorCall
import Link.ServiceCall

/-! Construct the digest contract from the table built by the selector
  loop. Output bytes occupy the 32 bytes just below its first descriptor. -/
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

variable {svc : Link.Services} {blocks width : Nat}

theorem HashSlots.digest
    (slots : HashSlots e v u slot) (abi : BaseArgs e.v v e.start b)
    (current : SegmentState e u lengths storage k pos rest st m a work calls cursor parts)
    (req : VectorRequest e.domain v w pc m start svc.user parts.length blocks) :
    Link.ServiceCall svc e.domain w m (start+255) svc.digestPC
      (decide ((svc.context.sha256 parts.flatten).length = 32))
      (Link.outputRAM m (HashOp.base v+136) 32 (svc.context.sha256 parts.flatten)) := by
  have top := req.stack.top
  have fits := req.stack.fits 2
  have := current.bound
  have := abi.sp
  have table := current.table
  rw [slots.buffer] at table
  rw [← req.output]
  apply Link.ServiceCall.digest (parts := parts) req.link req.context req.mode req.count
  rw [req.spans, req.output]
  refine ⟨by omega, fun i lo hi => req.stack.mapped i (by omega) (by omega),
    by omega, fun i lo hi => req.stack.mapped i (by omega) (by omega), .inr (by omega), ?_⟩
  intro j xs found
  obtain ⟨p, ptr, size, span, _, valid⟩ := table j xs found
  have := valid.1
  exact ⟨p, ptr, size, span, by omega⟩

theorem hashWidth {args : Bytes}
    (fields : ReleaseHashFields.read ReleaseHashFields.byte args = some ((width,len),tags)) :
    width ≤ 32 := by
  cases args with
  | nil => contradiction
  | cons field bs =>
    by_cases short : 32 ≤ field.toNat
    · rw [ReleaseHashFields.inline _ _ short] at fields
      cases fields
      omega
    cases bs with
    | nil =>
      have eq := (Prod.mk.inj (ReleaseHashFields.split_eq field)).2
      simp [ReleaseHashFields.read, ReleaseHashFields.byte, bind, StateT.bind, eq,
        Nat.div_eq_of_lt (Nat.lt_of_not_ge short)] at fields
    | cons c rest =>
      rw [ReleaseHashFields.extended _ _ _ (Nat.lt_of_not_ge short)] at fields
      split at fields <;> try contradiction
      cases fields
      omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
