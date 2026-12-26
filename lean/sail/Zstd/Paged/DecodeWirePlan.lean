import RegScript.ZstdPlan
import Zstd.Paged.MatchOutput

/-! A block contributes one ordered list of planner writes, starting at
    the current output position. Concatenation uses the checked length
    from the same sequence accounting as the wire decoder. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode


noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Zstd.Native ZstdBounds

def Marked (o : Output) (a z : RAM) (pos : Nat) (trace : List Block) :=
  o.last ≠ 0 → ∀ i, i*2048 < o.size →
    readLE z 2 (o.last+2 * i) =
      (locateBlocks pos trace).foldl (record i) (readLE a 2 (o.last+2 * i))

private theorem locate_append (pos lit room : Nat) (after : Nat → List PlannedMatch)
    (steps : List Sequence)
    (done : (sequences 16384 pos lit room steps steps.length).complete) :
    locate pos lit after steps = locate pos lit (fun _ => []) steps ++
      after (pos+(sequences 16384 pos lit room steps steps.length).written) := by
  induction steps generalizing pos lit room with
  | nil => simp [locate, sequences]
  | cons step steps ih =>
    simp only [List.length_cons,sequences] at done ⊢
    split at done
    · contradiction
    · rename_i fits
      rw [if_neg fits]
      split at done
      · contradiction
      · rename_i dist
        rw [if_neg dist]
        simp only [locate,List.cons_append,Nat.add_assoc]
        rw [ih _ _ _ done,Nat.add_assoc,Nat.add_assoc step.literals]

theorem Marked.cons {o : Output} {a z m : RAM} {pos n bound : Nat}
    {b : Zstd.Decoded} {trace : List Block} (first : Marked o a z pos [b.trace])
    (rest : Marked o z m n trace)
    (done : (block 16384 pos bound b.trace).complete)
    (length : n = pos+(block 16384 pos bound b.trace).written) :
    Marked o a m pos (b.trace :: trace) := by
  intro active i small
  rw [rest active i small,first active i small,← List.foldl_append]
  unfold block at done length
  split at done
  · contradiction
  rename_i valid
  rw [if_neg valid] at length
  subst n
  rw [locateBlocks,locateBlocks,locate_append pos _ _ (fun n => locateBlocks n trace) _ done]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
