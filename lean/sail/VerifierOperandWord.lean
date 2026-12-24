import VerifierUleb
import RegScript.RV.Verifier.OperandWord

/-! Run the linked ULEB32 reader on an operand suffix. Recover the
stored value on success and the write footprint on either status. -/
namespace RegScript.RV64.SailProof

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {r v w : Registers} {m a : RAM}
  {pc fuel rd dst p n : Nat} {bs : List UInt8}

theorem operand_word {image : List Nat} {base : Nat} (leaf : Link.Leaf image base ulebBytes)
    (first : Link.AtPC image domain s fuel base v m)
    (link : v 1 = address pc)
    (reader : v 10 = rd) (output : v 11 = dst)
    (mapped : Mapped domain 24 rd) (program : Mapped domain n p)
    (h : OperandReader rd p n m bs) (fits : dst+4 ≤ 2^64)
    (away : dst+4 ≤ rd ∨ rd+24 ≤ dst) (other : dst+4 ≤ p ∨ p+n ≤ dst) :
    let parsed := OperandReader.word32 bs
    ∃ w a, Preserved v w ∧ w 10 = (if parsed.isSome then 1 else 0) ∧
      Link.AtPC image domain s (fuel+54) pc w a ∧
      readLE a 8 (rd+16) = n-bs.length + consumedDigits (bs.map UInt8.toFin) ∧
      (∀ i, (i < rd+16 ∨ rd+24 ≤ i) → (parsed = none ∨ i < dst ∨ dst+4 ≤ i) → a i = m i) ∧
      ∀ x rest, parsed = some (x,rest) → OperandReader rd p n a rest ∧ readLE a 4 dst = x := by
  let wire := bs.map UInt8.toFin
  have total : n-bs.length+wire.length = n := by
    rw [show wire.length = bs.length from List.length_map _, Nat.sub_add_cancel h.remaining]
  have := h.separate
  have := h.remaining
  have input : UlebInput domain m (v 10) (v 11) p (n-bs.length) wire := by
    rw [reader, output]
    refine ⟨h.room, fits, by rw [total]; exact h.fits, by rw [total]; exact h.range,
      by omega, by omega, mapped, ?_, h.data, h.size.trans total.symm, h.pos, h.fin_bytes⟩
    exact fun i lo hi => program i (by omega) (by omega)
  obtain ⟨t, steps, entry, cover⟩ := first
  obtain ⟨⟨w, abi, value, u, run, done⟩, index, word, keep⟩ :=
    verifier_uleb leaf entry cover link input
  rw [reader, output] at done index word keep
  have eq : (OperandReader.word32 bs).isSome = (RegScript.Header.readU32 wire).isSome :=
    Option.isSome_map
  refine ⟨w, _, abi, by rw [eq]; exact value, ⟨u, steps.append run, done⟩, index,
    fun i lo hi => keep i lo (hi.imp_left (by simp [OperandReader.word32, wire])), ?_⟩
  intro x rest ok
  obtain ⟨⟨k, tail⟩, parsed, pair⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
  obtain ⟨written, suffix⟩ := word k tail parsed
  have count : consumedDigits wire ≤ bs.length := by
    unfold consumedDigits
    rw [show wire.length = bs.length from List.length_map _]
    omega
  rw [suffix, show wire = bs.map UInt8.toFin by rfl, OperandReader.drop_bytes]
  exact ⟨h.after_read count away other index (fun i lo hi => keep i lo (Or.inr hi)), written⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
