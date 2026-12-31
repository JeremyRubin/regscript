import Zstd.Paged.FastReady
import Zstd.Paged.LocalAdvance

/-! The linked contiguous copy calls advance with the sum of the
    literal and match lengths. One callback covers both writes. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Fast

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open FourHNative (nativeSchedule)
open ZstdMatch (pagePieces copyPieces)

variable {domain : Nat → Prop} {o : Output} {m a z initial bytes : RAM} {s : Cpu}
  {w v u : Registers} {pos lit len dist stack fuel : Nat} {input output : Zstd.Bytes}

def Answer (domain : Nat → Prop) (o : Output) (w : Registers) (m initial : RAM)
    (pos lit len dist : Nat) (input : Zstd.Bytes) (back : Cpu) (events : List Delivery) :=
  let a := matched o m (w 2) pos lit len dist
  let final := o.after a pos (lit+len)
  ∃ v output, Block.CopyMatch.Held w v ∧ Resume domain back (ZstdPC.block+954) v final ∧
    Zstd.wireCopy (some o.slot) input dist len = some output ∧ output.size = pos+(lit+len) ∧
    o.History final initial (Zstd.memory output) output.size ∧
    o.stream (Zstd.memory input) pos ++ events = o.stream (Zstd.memory output) output.size

theorem ReadyMatch.finish (h : ReadyMatch domain o w m initial pos lit len dist input)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1368) w m) :
    ThroughPages domain o.visit o.arg (Answer domain o w m initial pos lit len dist input) s := by
  have copied := Block.zstdCopyMatch hit h.copy (by rw [h.literals,h.count])
  apply ThroughPages.memory copied
  rintro back ⟨k,t,hold,dst,amount,go⟩
  have start := go.then_tail verifier_image (by decide) (Replay.direct_call zstd_sequence_advance.call t)
  have advanced := localAdvance start h.fragment (dst.trans h.ptr)
    (by change t 11 = _; rw [amount,h.literals,h.length]) rfl
  apply advanced.map
  rintro result events ⟨eq,v,keep,resume⟩
  obtain ⟨output,answer,total,same⟩ := h.span.wire h.size
  have buf := matched.buffer h.layout h.span h.buffer h.bytes
  have final := h.fragment.history h.installed (bytes := ZstdCopy.copy
    (Zstd.memory input) (pos+lit) dist len) (by rw [← Nat.add_assoc]; exact buf)
  refine ⟨v,output,?_,resume,answer,total,?_,?_⟩
  · intro i ne quiet free
    exact (keep i ne quiet).trans ((show put t 1 (address (ZstdPC.block+954)) i = t i from
      if_neg ne).trans (hold i ne quiet free))
  · rw [total]
    exact final.congr fun i hi => same i (by omega)
  rw [eq,total]
  apply h.fragment.stream (initial := initial)
  · rw [← Nat.add_assoc]
    exact fun i hi => (buf i hi).trans (Zstd.Physical.replay_congr o.slot initial same i)
  exact fun i hi => Zstd.wire_prefix answer i (by have := h.size; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Fast
