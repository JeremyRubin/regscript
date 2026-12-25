import VerifierTake
import RegScript.RV.Verifier.OperandReader

/-! Reader operations for a mapped program suffix. Each path
goes through the linked body and returns to the supplied site. -/
namespace RegScript.RV64.SailProof

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {s : Cpu} {v : Registers} {m : RAM} {domain : Nat → Prop}
  {image : List Nat} {base fuel pc rd p n k dst : Nat} {bs : List UInt8} {b : UInt8}

theorem operand_skip (leaf : Link.Leaf image base rsTakeBytes)
    (first : Link.AtPC image domain s fuel base v m)
    (link : v 1 = address pc)
    (reader : v 10 = rd) (count : v 11 = k) (null : v 12 = 0)
    (mapped : Mapped domain 24 rd) (h : OperandReader rd p n m bs) :
    ∃ w, Preserved v w ∧
      if k ≤ bs.length then
        w 10 = 1 ∧ Link.AtPC image domain s (fuel+18) pc w (OperandReader.advance rd n bs k m) ∧
          OperandReader rd p n (OperandReader.advance rd n bs k m) (bs.drop k)
      else w 10 = 0 ∧ Link.AtPC image domain s (fuel+18) pc w m := by
  obtain ⟨t, steps, entry, cover⟩ := first
  have total := Nat.sub_add_cancel h.remaining
  obtain ⟨w, keep, value, u, run, done, after⟩ := verifier_take leaf entry cover link
    (by rw [reader]; exact h.room) (by rw [null]; decide)
    (show n-bs.length+bs.length < 2^64 by rw [total]; exact h.fits)
    (Or.inl null) (by rw [reader]; exact mapped)
    (data := p) (by rw [reader]; exact h.data) (by rw [reader, total]; exact h.size)
    (by rw [reader]; exact h.pos)
  rw [count] at value
  rw [reader, count, null, Take.after, Take.output, if_pos rfl] at after
  refine ⟨w, keep, ?_⟩
  split
  · rename_i ok
    rw [if_pos ok] at value after
    exact ⟨value, ⟨u, steps.append run, done, after⟩, h.skip ok⟩
  rename_i bad
  rw [if_neg bad] at value after
  exact ⟨value, u, steps.append run, done, after⟩

def operandByteRAM (rd dst n : Nat) (bs : List UInt8) (m : RAM) :=
  match bs with
  | [] => m
  | b :: rest => storeLE (OperandReader.advance rd n (b :: rest) 1 m) 1 dst b.toNat

open RVReader in
theorem verifier_byte {image : List Nat} {base : Nat} (leaf : Link.Leaf image base rsByteBytes)
    (entry : Ready s v (ptr base)) (ram : Covers s m domain) (link : v 1 = address pc)
    (mapped : Mapped domain 24 (v 10)) (program : bs ≠ [] → Mapped domain n p)
    (h : OperandReader (v 10) p n m bs) (fits : v 11 < 2^64) :
    ∃ w, Preserved v w ∧ w 10 = (if bs.head?.isSome then 1 else 0) ∧
      Link.AtPC image domain s 12 pc w (operandByteRAM (v 10) (v 11) n bs m) := by
  have total := Nat.sub_add_cancel h.remaining
  have path := call_byte v (v 10) (v 11) p (n-bs.length) bs h.room fits
    (by rw [total]; exact h.fits) (by rw [total]; exact h.range)
  rw [call, put_same (show v 10 = v 10 from rfl), put_same (show v 11 = v 11 from rfl)] at path
  have := h.remaining
  have := h.separate
  have ok : consistent (byteEvents (v 10) (v 11) p (n-bs.length) bs) m := by
    cases bs with
    | nil => exact ⟨h.size.trans total.symm, h.pos, trivial⟩
    | cons b rest =>
      refine ⟨h.size.trans total.symm, h.pos, h.data, ?_, trivial⟩
      exact (read_disjoint _ _ _ _ _ _ (by simp only [List.length_cons] at *; omega)).trans h.head
  have reads (k a x : Nat) (mem : Event.read k a x ∈ byteEvents (v 10) (v 11) p (n-bs.length) bs) :
      Mapped domain k a := by
    cases bs with
    | nil =>
      simp [byteEvents, header] at mem
      rcases mem with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
        exact fun i lo hi => mapped i (by omega) (by omega)
    | cons b rest =>
      simp [byteEvents, header, visit] at mem
      rcases mem with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact fun i lo hi => mapped i (by omega) (by omega)
      · exact fun i lo hi => mapped i (by omega) (by omega)
      · exact fun i lo hi => mapped i lo (by omega)
      simp only [List.length_cons] at *
      exact fun i lo hi => program (by simp) i (by omega) (by omega)
  have run := leaf.invoke entry ram link path ok reads
  cases bs <;> exact run

theorem operand_eof (leaf : Link.Leaf image base rsByteBytes)
    (first : Link.AtPC image domain s fuel base v m)
    (link : v 1 = address pc)
    (reader : v 10 = rd) (mapped : Mapped domain 24 rd)
    (h : OperandReader rd p n m []) :
    ∃ w, Preserved v w ∧ w 10 = 0 ∧ Link.AtPC image domain s (fuel+12) pc w m := by
  obtain ⟨t, steps, entry, ram⟩ := first
  obtain ⟨a, eq, _⟩ := entry.gprs 10
  have fits : v 11 < 2^64 := by change a.toNat = v 11 at eq; rw [← eq]; exact a.isLt
  subst rd
  obtain ⟨w, keep, zero, u, next, done⟩ := verifier_byte leaf entry ram link mapped
    (fun ne => False.elim (ne rfl)) h fits
  exact ⟨w, keep, zero, u, steps.append next, done⟩

theorem operand_byte (leaf : Link.Leaf image base rsByteBytes)
    (first : Link.AtPC image domain s fuel base v m)
    (link : v 1 = address pc)
    (reader : v 10 = rd) (output : v 11 = dst)
    (mapped : Mapped domain 24 rd) (program : Mapped domain n p)
    (h : OperandReader rd p n m (b :: bs)) (fits : dst < 2^64)
    (away : dst < rd ∨ rd+24 ≤ dst) (other : dst < p ∨ p+n ≤ dst) :
    let a := storeLE (OperandReader.advance rd n (b :: bs) 1 m) 1 dst b.toNat
    ∃ w, Preserved v w ∧ w 10 = 1 ∧ Link.AtPC image domain s (fuel+12) pc w a ∧
      OperandReader rd p n a bs ∧ readLE a 1 dst = b.toNat := by
  subst rd dst
  obtain ⟨t, steps, entry, ram⟩ := first
  obtain ⟨w, keep, one, u, next, done⟩ := verifier_byte leaf entry ram link mapped
    (fun _ => program) h fits
  exact ⟨w, keep, one, ⟨u, steps.append next, done⟩, h.byte _ away other,
    read_store _ 1 _ _ b.toNat_lt⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
