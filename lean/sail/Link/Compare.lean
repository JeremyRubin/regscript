import Link.Image
import RegScript.RVSpills

/-! The linked memcmp import is at 0x4000c. Both arguments must be
  readable for the same length and may alias. Only equality is observed.
  The host returns a sign-extended C int in a0, which seqz tests at XLEN. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

structure CompareCall (domain : Nat → Prop) (w : Registers) (pc : Nat) : Prop where
  link : w 1 = address pc
  nonempty : w 12 ≠ 0
  room : w 10+w 12 ≤ 2^64
  left : Mapped domain (w 12) (w 10)
  bound : w 11+w 12 ≤ 2^64
  right : Mapped domain (w 12) (w 11)

structure CompareResult (m : RAM) (w t : Registers) : Prop where
  signed : t 10 = rv.signed 32 (rv.low (t 10))
  zero : rv.low (t 10) = 0 ↔ ∀ i < w 12, readLE m 1 (w 10 + i) = readLE m 1 (w 11 + i)

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {w t : Registers}
  {pc fuel : Nat} {m : RAM}

theorem CompareResult.equal (result : CompareResult m w t) :
    t 10 = 0 ↔ ∀ i < w 12, readLE m 1 (w 10 + i) = readLE m 1 (w 11 + i) := by
  rw [← result.zero]
  constructor
  · intro h
    rw [h]
    rfl
  intro h
  exact result.signed.trans (by rw [h]; rfl)

private theorem resultWord (m : RAM) (w : Registers) :
    ∃ word : Word, CompareResult m w (put w 10 word.toNat) := by
  by_cases same : ∀ i < w 12, readLE m 1 (w 10 + i) = readLE m 1 (w 11 + i)
  · refine ⟨0#64, ?_, iff_of_true (show rv.low 0 = 0 by decide +kernel) same⟩
    exact (show 0 = rv.signed 32 (rv.low 0) by decide +kernel)
  refine ⟨1#64, ?_, iff_of_false (show rv.low 1 ≠ 0 by decide +kernel) same⟩
  exact (show 1 = rv.signed 32 (rv.low 1) by decide +kernel)

private theorem returnWord {addr : Word} (ready : Ready s w addr) (mem : Covers s m domain)
    (word target : Word) :
    ∃ back, Ready back (put w 10 word.toNat) target ∧ Covers back m domain := by
  have staged := ready.stage target
  have stored := staged.write (10#5) word
  have cover : Covers (write (setReg s .nextPC target) (10#5) word) m domain :=
    mem.same (write_mem (setReg s .nextPC target) (10#5) word)
  exact ⟨_, stored.tick.2, cover.same rfl⟩

/-- Construct a possible return from any actual call, preserving all
  memory. Consumers can quantify over every conforming return. -/
theorem CompareCall.resume (call : CompareCall domain w pc)
    (hit : AtPC text domain s fuel 49155 w m) :
    ∃ back t, Ready back t (ptr pc) ∧ Covers back m domain ∧ Restores w t ∧
      CompareResult m w t := by
  obtain ⟨start, _, ready, mem⟩ := hit
  obtain ⟨word, result⟩ := resultWord m w
  obtain ⟨back, after, covered⟩ := returnWord ready mem word (BitVec.ofNat 64 (w 1))
  rw [call.link] at after
  exact ⟨back, _, after, covered, fun i _ quiet => Preserved.put_reg w 10 word.toNat rfl i quiet, result⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
