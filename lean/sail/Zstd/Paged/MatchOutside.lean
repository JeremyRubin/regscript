import Zstd.Paged.MatchRun

/-! The loop modifies fields of the output record, the selected
    buffer and optionally the planner's last-use array. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier ZstdMatch

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}


def execute (o : Output) (m : RAM) (pos dist len : Nat) :=
  if 0 < dist ∧ dist ≤ 16384 ∧ dist ≤ pos then run o m pos dist len else (0,m,[])

theorem run.status (o : Output) (m : RAM) (pos dist len : Nat) :
    (run o m pos dist len).1 ≤ 1 := by
  induction len using Nat.strongRecOn generalizing m pos with
  | ind len ih =>
    rw [run]
    split
    · rename_i live
      split
      · have := piece_bounds (p := pos) (d := dist) live
        exact ih (len-pieceLength pos dist len) (by omega) _ _
      exact Nat.zero_le _
    exact Nat.le_refl _

theorem execute.status (o : Output) (m : RAM) (pos dist len : Nat) :
    (execute o m pos dist len).1 ≤ 1 := by
  unfold execute
  split
  · exact run.status _ _ _ _ _
  exact Nat.zero_le _

theorem run.outside (o : Output) (m : RAM) (pos dist len i : Nat)
    (size : pos+len ≤ o.size)
    (loc : i < o.ptr+8 ∨ o.ptr+12 ≤ i) (owners : i < o.ptr+24 ∨ o.ptr+160 ≤ i)
    (buffer : i < o.base ∨ o.base+131072 ≤ i)
    (last : o.last ≠ 0 → i < o.last ∨ o.last+o.lastBytes ≤ i) :
    (run o m pos dist len).2.1 i = m i := by
  induction len using Nat.strongRecOn generalizing m pos with
  | ind len ih =>
    rw [run]
    split
    · rename_i live
      split
      · obtain ⟨yes,le,room,_⟩ := piece_bounds (p := pos) (d := dist) live
        have := o.slot_lt (pos/2048)
        dsimp only
        rw [ih _ (by omega) _ _ (by omega),Output.after,store_outside _ _ _ _ _ loc,
          copied.outside _ _ _ _ _ i (by unfold Output.address Output.page; omega),
          preparedRAM,o.note_outside _ _ _ i (by omega) last,o.install_outside _ _ i owners]
      exact o.install_outside _ _ i owners
    rfl

theorem execute.outside (o : Output) (m : RAM) (pos dist len i : Nat)
    (size : pos+len ≤ o.size)
    (loc : i < o.ptr+8 ∨ o.ptr+12 ≤ i) (owners : i < o.ptr+24 ∨ o.ptr+160 ≤ i)
    (buffer : i < o.base ∨ o.base+131072 ≤ i)
    (last : o.last ≠ 0 → i < o.last ∨ o.last+o.lastBytes ≤ i) :
    (execute o m pos dist len).2.1 i = m i := by
  unfold execute
  split
  · exact run.outside _ _ _ _ _ _ size loc owners buffer last
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
