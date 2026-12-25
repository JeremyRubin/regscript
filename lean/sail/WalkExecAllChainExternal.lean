import WalkExecAllChainDone
import WalkExecAllChainFallback

/-! The accelerated callback receives only the original prefix and seed.
  Its ninth argument occupies the outgoing stack slot below both. -/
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

variable {svc : Link.Services} {prior : State} {seed : Bytes}
  {p idx stop width size total helper target : Nat} {effects : ReleaseControl.Effects State}
  {defs : List Routine}

theorem HashSpan.chainCall
    (span : HashSpan e lengths storage prior v m 32 p seed)
    (abi : BaseArgs e.v v e.start b)
    (descriptors : SegmentOp.Descriptors e.domain m (HashOp.base v+168) parts (SegmentValid e))
    (slot : svc.chainPC = some target)
    (count : parts.length ≤ 62) (limit : parts.flatten.length+width+size ≤ 1024)
    (len : seed.length = size) (minSize : 1 ≤ size) (maxSize : size ≤ 32)
    (low : 1 ≤ width) (high : width ≤ 8) (endBound : stop ≤ 255) (order : idx < stop)
    (req : ChainRequest e.domain v w pc (storeLE m 8 (HashOp.base v) (HashOp.base v+136))
      (start+344) p parts.length idx stop width size total)
    (user : w 10 = svc.user)
    (out : readLE (storeLE m 8 (HashOp.base v) (HashOp.base v+136)) 8 (w 2) =
      HashOp.base v+136) :
    let result := VM.chainRounds svc.context parts.flatten width size idx (stop - idx) seed
    Link.ServiceCall svc e.domain w (storeLE m 8 (HashOp.base v) (HashOp.base v+136))
      (start+344) target result.isSome
      (Link.outputRAM (storeLE m 8 (HashOp.base v) (HashOp.base v+136))
        (HashOp.base v+136) size (result.getD [])) := by
  have := req.stack.top
  have := req.stack.fits 2
  have := abi.sp
  have := req.sp
  have := span.valid.1
  refine Link.ServiceCall.chain slot req.link user req.count req.len req.beginAt req.endAt
    req.counter (fun i lo hi => req.stack.mapped i (by omega) (by omega)) out ?_ ?_ ?_
    order endBound low high minSize maxSize len count limit
  · rw [req.spans]
    refine ⟨by omega, fun i lo hi => req.stack.mapped i (by omega) (by omega),
      by omega, fun i lo hi => req.stack.mapped i (by omega) (by omega), .inr (by omega), ?_⟩
    intro j xs found
    obtain ⟨q, ptr, sz, borrow, _, ok⟩ := descriptors j xs found
    have := ok.1
    exact ⟨q, (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ptr,
      (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans sz,
      borrow.keep (fun i lo hi => store_outside _ _ _ _ _ (by omega)), by omega⟩
  · rw [req.seed]
    exact span.borrow.keep (fun i lo hi => store_outside _ _ _ _ _ (by omega))
  rw [req.seed]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
