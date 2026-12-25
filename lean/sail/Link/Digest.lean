import Link.Services

/-! A digest callback reads a vector of borrowed spans in order.
  A failed call may write the output buffer. Success fixes every byte. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure DigestInput (domain : Nat → Prop) (m : RAM) (ptr out : Nat)
    (parts : List Bytes) : Prop where
  room : ptr+16*parts.length ≤ 2^64
  mapped : Mapped domain (16*parts.length) ptr
  dest : out+32 ≤ 2^64
  output : Mapped domain 32 out
  apart : ptr+16*parts.length ≤ out ∨ out+32 ≤ ptr
  spans : ∀ j bs, parts[j]? = some bs →
    ∃ p, readLE m 8 (ptr+16*j) = p ∧ readLE m 8 (ptr+16*j+8) = bs.length ∧
      SourceOp.Borrow domain m p bs ∧ (p+bs.length ≤ out ∨ out+32 ≤ p ∨ bs = [])

def outputRAM (m : RAM) (out n : Nat) (reply : Bytes) (a : RAM) :=
  (∀ i, i < out ∨ out+n ≤ i → a i = m i) ∧
  (reply.length = n → ∀ i b, reply[i]? = some b → a (out + i) = b)

theorem outputRAM.exists (m : RAM) (out n : Nat) (reply : Bytes) :
    ∃ a, outputRAM m out n reply a := by
  refine ⟨fun j => if j < out ∨ out+n ≤ j then m j else reply[j-out]?.getD 0,
    fun i away => if_pos away, ?_⟩
  intro size i b found
  have := (List.getElem?_eq_some_iff.mp found).choose
  dsimp only
  rw [if_neg (by omega)]
  simp [found]

theorem outputRAM.borrow {domain : Nat → Prop} {m a : RAM} {out n : Nat} {reply : Bytes}
    (written : outputRAM m out n reply a) (room : out+n < 2^64)
    (mapped : Mapped domain n out) (size : reply.length = n) :
    SourceOp.Borrow domain a out reply := by
  subst n
  exact ⟨room, mapped, fun i b found => by simp [readLE, written.2 rfl i b found]⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
