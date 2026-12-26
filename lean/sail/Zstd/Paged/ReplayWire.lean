import Zstd.Paged.ReplayLoop
import Zstd.Paged.ReplayPlan
import RegScript.ZstdVisitPrefix

/-! Compare the match loop with the bytewise wire operation. Its
    copy guard holds after the linked distance checks. The source
    availability decision is made by the loop itself. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

open ZstdMatch (pieceLength pagePieces copyPieces)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {m a bytes initial next : RAM}
  {pos n count dist len : Nat}

def Corresponds (o : Output) (m initial : RAM) (input : Zstd.Bytes)
    (dist len status : Nat) (a : RAM) (events : List Delivery) : Prop :=
  match Zstd.wireCopy (some o.slot) input dist len with
  | none => status = 0
  | some output =>
    status = 1 ∧ output.size = input.size+len ∧ o.History a initial (Zstd.memory output) output.size ∧
      o.stream (Zstd.memory input) input.size ++ events =
        o.stream (Zstd.memory output) output.size ∧ Recorded o m a input.size dist len

theorem run.wire {input : Zstd.Bytes} (h : o.Layout domain)
    (hist : o.History m initial (Zstd.memory input) input.size)
    (visit : o.visit ≠ 0 → ∃ pc, o.visit = address pc)
    (ok : Zstd.guarded (some o.slot) input dist len) (cap : input.size+len ≤ o.size) :
    let result := run o m input.size dist len
    Corresponds o m initial input dist len result.1 result.2.1 result.2.2 := by
  intro result
  obtain ⟨status,success⟩ := run.replay h hist visit ok.1 ok.2.1 cap
  unfold Corresponds
  by_cases live : Zstd.checkPieces o.slot input.size dist (pagePieces input.size dist len)
  · obtain ⟨output,wire,size,_⟩ := Zstd.wire_replay o.slot initial input ok live
    rw [if_pos live] at status
    obtain ⟨after,stream⟩ := success status
    have same := Zstd.wire_bytes wire
    rw [wire]
    exact ⟨status,size,by rw [size]; exact after.congr same,
      by rw [size,stream,o.stream_congr same],run.recorded h cap status⟩
  rw [Zstd.wire_failed _ _ _ _ (.inr live)]
  rw [if_neg live] at status
  exact status

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
