import Link.Image
import RegScript.RVSpills

/-! The verifier ELF imports memset at 0x40004. Each call must reach
  that address by Sail execution. Resume at its link for every host
  return preserving the ABI and writing the specified byte range. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

def fillBytes (m : RAM) (dst byte n : Nat) : RAM :=
  fun p => if dst ≤ p ∧ p < dst+n then byte.toUInt8 else m p

structure FillCall (domain : Nat → Prop) (w : Registers) (pc : Nat) : Prop where
  link : w 1 = address pc
  fits : w 10+w 12 ≤ 2^64
  mapped : Mapped domain (w 12) (w 10)

inductive ThroughFills (text : List Nat) (domain : Nat → Prop) (post : Cpu → Prop) : Cpu → Prop where
  | done {s} : post s → ThroughFills text domain post s
  | call {s fuel pc w m} : AtPC text domain s fuel 49153 w m → FillCall domain w pc →
      (∀ back t, Ready back t (ptr pc) → Covers back (fillBytes m (w 10) (w 11) (w 12)) domain →
        Restores w t → ThroughFills text domain post back) → ThroughFills text domain post s

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {post other : Cpu → Prop}
  {w : Registers} {m : RAM} {pc fuel : Nat}

theorem ThroughFills.bind (run : ThroughFills text domain post s)
    (step : ∀ t, post t → ThroughFills text domain other t) : ThroughFills text domain other s := by
  induction run with
  | done h => exact step _ h
  | call hit valid _ ih => exact .call hit valid ih

theorem ThroughFills.map (run : ThroughFills text domain post s)
    (f : ∀ t, post t → other t) : ThroughFills text domain other s :=
  run.bind fun t h => .done (f t h)

private theorem coverFill (mem : Covers s m domain) (dst byte n : Nat) :
    ∃ t, t.regs = s.regs ∧ Covers t (fillBytes m dst byte n) domain := by
  induction n with
  | zero =>
    refine ⟨s, rfl, ?_⟩
    intro p mapped
    rw [mem p mapped, fillBytes, if_neg (by omega)]
  | succ n ih =>
    obtain ⟨t, same, prev⟩ := ih
    refine ⟨{t with mem := t.mem.insert (dst+n) byte.toUInt8.toBitVec}, same, ?_⟩
    intro p mapped
    by_cases endByte : dst+n = p
    · subst p
      simp [fillBytes]
    simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq, endByte, ↓reduceIte, prev p mapped, fillBytes]
    simp only [show (dst ≤ p ∧ p < dst+n.succ) ↔ (dst ≤ p ∧ p < dst+n) by omega]

/-- The continuation has a concrete witness even if the host leaves
    every general register unchanged. -/
theorem FillCall.resume (call : FillCall domain w pc) (hit : AtPC text domain s fuel 49153 w m) :
    ∃ back, Ready back w (BitVec.ofNat 64 (w 1)) ∧
      Covers back (fillBytes m (w 10) (w 11) (w 12)) domain := by
  obtain ⟨t, _, ready, mem⟩ := hit
  obtain ⟨u, same, covered⟩ := coverFill mem (w 10) (w 11) (w 12)
  have start : Ready u w (ptr 49153) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [same]; exact ready.isa
    · rw [same]; exact ready.mode
    · rw [same]; exact ready.security
    · unfold Gprs
      rw [same]; exact ready.gprs
    rw [same]; exact ready.here
  rw [call.link]
  exact ⟨_, (start.stage (ptr pc)).tick.2, covered⟩

theorem ThroughFills.nonempty (run : ThroughFills text domain post s) : ∃ t, post t := by
  induction run with
  | done h => exact ⟨_, h⟩
  | call hit valid _ ih =>
    obtain ⟨back, ready, covered⟩ := valid.resume hit
    rw [valid.link] at ready
    exact ih back _ ready covered (Restores.refl _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
