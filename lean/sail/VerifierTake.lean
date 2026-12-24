import Link.Leaf
import RegScript.RV.Verifier.Take

/-! Apply the reader's event proof at any checked address.
Only the reader structure is read. No byte of the borrowed span
needs to be loaded by rs_take itself. -/
namespace RegScript.RV64.SailProof

open Verifier RVReader

noncomputable section

set_option maxRecDepth 8192

variable {s : Cpu} {r : Registers} {m : RAM} {domain : Nat → Prop}
  {pc data pos left : Nat}

theorem take_mapped {rd : Nat} (header : Mapped domain 24 rd)
    (dst data pos n left k a v : Nat) (mem : Event.read k a v ∈ takeSteps rd dst data pos n left) :
    Mapped domain k a := by
  unfold takeSteps at mem
  split at mem
  · split at mem <;> simp at mem
    · rcases mem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals exact fun p lo hi => header p (by omega) (by omega)
    rcases mem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals exact fun p lo hi => header p (by omega) (by omega)
  simp at mem
  rcases mem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals exact fun p lo hi => header p (by omega) (by omega)

theorem verifier_take {image : List Nat} {base : Nat} (leaf : Link.Leaf image base rsTakeBytes)
    (entry : Ready s r (ptr base)) (ram : Covers s m domain)
    (link : r 1 = address pc)
    (room : r 10+24 ≤ 2^64) (dst : r 12+16 ≤ 2^64) (fits : pos+left < 2^64)
    (apart : r 12 = 0 ∨ r 12+16 ≤ r 10 ∨ r 10+24 ≤ r 12) (mapped : Mapped domain 24 (r 10))
    (ptr : readLE m 8 (r 10) = data) (size : readLE m 8 (r 10+8) = pos+left)
    (idx : readLE m 8 (r 10+16) = pos) :
    ∃ w, Preserved r w ∧ w 10 = (if r 11 ≤ left then 1 else 0) ∧
      Link.AtPC image domain s 18 pc w (Take.after m (r 10) (r 12) data pos (r 11) left) := by
  have valid : data < 2^64 := ptr ▸ read_fits _ 8 _
  have proof := run_take r data pos left valid room dst fits
  obtain ⟨ok, post⟩ := Take.memory ptr size idx apart (r 11)
  rw [← post]
  exact leaf.invoke entry ram link proof ok (take_mapped mapped _ _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
