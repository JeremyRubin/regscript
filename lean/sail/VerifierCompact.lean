import Link.Leaf
import RegScript.RV.Verifier.CompactResult

/-! Instantiate the relocated CompactSize leaf on mapped
reader and program bytes, including malformed inputs. -/
namespace RegScript.RV64.SailProof

open Verifier RVReader

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {s : Cpu} {v : Registers} {m : RAM} {domain : Nat → Prop}
  {fuel pc rd dst p n : Nat} {bs : List UInt8}

private theorem payload_mapped (h : Mapped domain bs.length p) (k a v : Nat)
    (mem : Event.read k a v ∈ payloadReads p bs) : Mapped domain k a := by
  induction bs generalizing p with
  | nil => contradiction
  | cons b bs ih =>
    rw [payloadReads, List.mem_cons, Event.read.injEq] at mem
    rw [List.length_cons] at h
    rcases mem with ⟨rfl,rfl,rfl⟩ | rest
    · exact fun i lo hi => h i lo (by omega)
    exact ih (fun i lo hi => h i (by omega) (by omega)) rest

theorem compact_mapped (head : Mapped domain 24 rd)
    (program : Mapped domain bs.length (p+(n-bs.length)))
    (bound : bs.length ≤ n) (k a v : Nat)
    (mem : Event.read k a v ∈ compactEvents rd dst p (n-bs.length) bs) :
    Mapped domain k a := by
  simp only [compactEvents, header, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, Event.read.injEq] at mem
  rcases mem with (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) | more
  · exact fun i lo hi => head i (by omega) (by omega)
  · exact fun i lo hi => head i (by omega) (by omega)
  cases bs with
  | nil => contradiction
  | cons tag tail =>
    simp only [visit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq, false_or, Event.read.injEq, List.length_cons] at more
    rw [List.length_cons] at bound program
    rcases more with (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) | last
    · exact fun i lo hi => head i lo (by omega)
    · exact fun i lo hi => program i (by omega) (by omega)
    unfold tailEvents at last
    split at last
    · simp at last
    dsimp only at last
    split at last
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, reduceCtorEq, false_or,
        or_false] at last
      refine payload_mapped ?_ _ _ _ last
      rw [List.length_take]
      exact fun i lo hi => program i (by omega) (by omega)
    contradiction

theorem verifier_compact {image : List Nat} {base : Nat} (leaf : Link.Leaf image base rsCompactBytes)
    (entry : Ready s v (ptr base)) (cover : Covers s m domain) (link : v 1 = address pc)
    (reader : v 10 = rd) (output : v 11 = dst)
    (mapped : Mapped domain 24 rd) (program : Mapped domain n p)
    (h : OperandReader rd p n m bs) (fits : dst+8 ≤ 2^64) :
    ∃ w, Preserved v w ∧ w 10 = (if (VM.readCompact bs).isSome then 1 else 0) ∧
      Link.AtPC image domain s 80 pc w (Compact.after rd dst p n bs m) := by
  have total := Nat.sub_add_cancel h.remaining
  have path := call_compact v rd dst p (n-bs.length) bs h.room fits
    (by rw [total]; exact h.fits) (by rw [total]; exact h.range)
  rw [call, put_same reader, put_same output] at path
  exact leaf.invoke entry cover link
    path (Compact.memory h dst) (compact_mapped mapped
      (fun i lo hi => program i (by omega) (by have := h.remaining; omega)) h.remaining)

theorem operand_compact {image : List Nat} {base : Nat} (leaf : Link.Leaf image base rsCompactBytes)
    (first : Link.AtPC image domain s fuel base v m)
    (link : v 1 = address pc)
    (reader : v 10 = rd) (output : v 11 = dst)
    (mapped : Mapped domain 24 rd) (program : Mapped domain n p)
    (h : OperandReader rd p n m bs) (fits : dst+8 ≤ 2^64)
    (away : dst+8 ≤ rd ∨ rd+24 ≤ dst) (other : dst+8 ≤ p ∨ p+n ≤ dst) :
    let a := Compact.after rd dst p n bs m
    ∃ w, Preserved v w ∧ w 10 = (if (VM.readCompact bs).isSome then 1 else 0) ∧
      Link.AtPC image domain s (fuel+80) pc w a ∧
      ∀ x rest, VM.readCompact bs = some (x,rest) →
        OperandReader rd p n a rest ∧ readLE a 8 dst = x := by
  obtain ⟨t, steps, entry, cover⟩ := first
  obtain ⟨w, keep, value, u, run, done⟩ :=
    verifier_compact leaf entry cover link reader output mapped program h fits
  exact ⟨w, keep, value, ⟨u, steps.append run, done⟩,
    fun _ _ parsed => Compact.success h away other parsed⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
