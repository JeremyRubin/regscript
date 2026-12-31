import WalkExecAllHashEntry
import WalkExecAllSegmentEnter
import WalkExecAllSegmentDecode

/-! Keep the seed span and CHAIN operands outside the descriptor array. -/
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

structure HashSlots (e : Main) (v u : Registers) (slot : Nat) : Prop
    extends SegmentArgs e u where
  sp : u 2 = HashOp.base v
  buffer : u 12 = HashOp.base v+184
  dest : u 13 = HashOp.base v+slot
  endCount : slot+8 ≤ 184

theorem HashSlots.resume {ok : Bool}
    (slots : HashSlots e v u slot) (abi : BaseArgs e.v v e.start b)
    (frame : HashOp.Active e.domain v u (e.start+258) m)
    (answer : PolicyOp.Answer e.text e.domain s u pc a ok)
    (saved : SegmentSaved e u a m) :
    ∃ n w, HashOp.Active e.domain v w (e.start+258) a ∧ w 10 = ok.toNat ∧ w 19 = u 19 ∧
      Link.AtPC e.text e.domain s n pc w a := by
  obtain ⟨n, w, held, status, hit⟩ := answer
  have := slots.sp
  have := slots.buffer
  have := slots.dest
  have := slots.endCount
  have := abi.sp
  exact ⟨n, w, frame.keep held (fun j lo hi => saved j (by omega)), status, held 19 rfl, hit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
