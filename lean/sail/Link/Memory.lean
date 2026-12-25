import Link.Move
import Link.Compare

/-! Execution can interleave copies and comparisons. Keep the
  narrower copy-only contract for the writers themselves. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

inductive ThroughMemory (text : List Nat) (domain : Nat → Prop) (post : Cpu → Prop) : Cpu → Prop where
  | done {s} : post s → ThroughMemory text domain post s
  | move {s fuel pc w m} : AtPC text domain s fuel 49154 w m → MoveCall domain w pc →
      (∀ back t, Ready back t (ptr pc) → Covers back (moveBytes m (w 10) (w 11) (w 12)) domain →
        Restores w t → ThroughMemory text domain post back) → ThroughMemory text domain post s
  | compare {s fuel pc w m} : AtPC text domain s fuel 49155 w m → CompareCall domain w pc →
      (∀ back t, Ready back t (ptr pc) → Covers back m domain → Restores w t →
        CompareResult m w t → ThroughMemory text domain post back) → ThroughMemory text domain post s

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {post other : Cpu → Prop}

theorem ThroughMoves.memory (run : ThroughMoves text domain post s) :
    ThroughMemory text domain post s := by
  induction run with
  | done h => exact .done h
  | call hit valid _ ih => exact .move hit valid ih

theorem ThroughMemory.bind (run : ThroughMemory text domain post s)
    (step : ∀ t, post t → ThroughMemory text domain other t) :
    ThroughMemory text domain other s := by
  induction run with
  | done h => exact step _ h
  | move hit valid _ ih => exact .move hit valid ih
  | compare hit valid _ ih => exact .compare hit valid ih

theorem ThroughMemory.map (run : ThroughMemory text domain post s)
    (step : ∀ t, post t → other t) : ThroughMemory text domain other s :=
  run.bind fun t h => .done (step t h)

theorem ThroughMemory.nonempty (run : ThroughMemory text domain post s) : ∃ t, post t := by
  induction run with
  | done h => exact ⟨_, h⟩
  | move hit valid _ ih =>
    obtain ⟨back, ready, covered⟩ := valid.resume hit
    rw [valid.link] at ready
    exact ih back _ ready covered (Restores.refl _)
  | compare hit valid _ ih =>
    obtain ⟨back, t, ready, covered, same, reply⟩ := valid.resume hit
    exact ih back t ready covered same reply

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
