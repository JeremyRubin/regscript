import Link.Move
import Link.Compare
import Link.Fill
import Link.Host

/-! Callers resume after any return satisfying the memory routine's
  contract. memcpy requires disjoint spans. memmove and memcmp allow
  overlap. Libc.memory supplies the returns from the linked code. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

structure CopyCall (domain : Nat → Prop) (w : Registers) (pc : Nat) : Prop
    extends MoveCall domain w pc where
  separate : w 10+w 12 ≤ w 11 ∨ w 11+w 12 ≤ w 10

inductive ThroughMemory (text : List Nat) (domain : Nat → Prop) (post : Cpu → Prop) : Cpu → Prop where
  | done {s} : post s → ThroughMemory text domain post s
  | copy {s fuel pc w m} : AtPC text domain s fuel 49152 w m → CopyCall domain w pc →
      (∀ back t, Ready back t (ptr pc) → Covers back (moveBytes m (w 10) (w 11) (w 12)) domain →
        Restores w t → ThroughMemory text domain post back) → ThroughMemory text domain post s
  | fill {s fuel pc w m} : AtPC text domain s fuel 49153 w m → FillCall domain w pc →
      (∀ back t, Ready back t (ptr pc) → Covers back (fillBytes m (w 10) (w 11) (w 12)) domain →
        Restores w t → ThroughMemory text domain post back) → ThroughMemory text domain post s
  | move {s fuel pc w m} : AtPC text domain s fuel 49154 w m → MoveCall domain w pc →
      (∀ back t, Ready back t (ptr pc) → Covers back (moveBytes m (w 10) (w 11) (w 12)) domain →
        Restores w t → ThroughMemory text domain post back) → ThroughMemory text domain post s
  | compare {s fuel pc w m} : AtPC text domain s fuel 49155 w m → CompareCall domain w pc →
      (∀ back t, Ready back t (ptr pc) → Covers back m domain → Restores w t →
        CompareResult m w t → ThroughMemory text domain post back) → ThroughMemory text domain post s

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {post other : Cpu → Prop}

theorem ThroughFills.memory (run : ThroughFills text domain post s) :
    ThroughMemory text domain post s := by
  induction run with
  | done h => exact .done h
  | call hit valid _ ih => exact .fill hit valid ih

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
  | copy hit valid _ ih => exact .copy hit valid ih
  | fill hit valid _ ih => exact .fill hit valid ih
  | move hit valid _ ih => exact .move hit valid ih
  | compare hit valid _ ih => exact .compare hit valid ih

theorem ThroughMemory.map (run : ThroughMemory text domain post s)
    (step : ∀ t, post t → other t) : ThroughMemory text domain other s :=
  run.bind fun t h => .done (step t h)

theorem CopyCall.resume {s : Cpu} {fuel pc : Nat} {w : Registers} {m : RAM}
    (_call : CopyCall domain w pc) (hit : AtPC text domain s fuel 49152 w m) :
    ∃ back t, Ready back t (BitVec.ofNat 64 (w 1)) ∧
      Covers back (moveBytes m (w 10) (w 11) (w 12)) domain ∧ Restores w t ∧ t 10 = w 10 := by
  have fits : w 10 < 2^64 := by
    obtain ⟨_, _, atCall, _⟩ := hit
    obtain ⟨x, value, _⟩ := atCall.gprs 9
    change x.toNat = w 10 at value
    rw [← value]
    exact x.isLt
  exact hit.hostReturn _ fits

theorem ThroughMemory.nonempty (run : ThroughMemory text domain post s) : ∃ t, post t := by
  induction run with
  | done h => exact ⟨_, h⟩
  | copy hit valid _ ih =>
    obtain ⟨back, t, ready, covered, restored, _⟩ := valid.resume hit
    rw [valid.link] at ready
    exact ih back t ready covered restored
  | fill hit valid _ ih =>
    obtain ⟨back, ready, covered⟩ := valid.resume hit
    rw [valid.link] at ready
    exact ih back _ ready covered (Restores.refl _)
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
