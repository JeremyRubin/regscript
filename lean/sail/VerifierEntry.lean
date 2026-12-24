import VerifierFetch
import RegScript.RV.Verifier.Entry

/-! A closed Sail run from rs_verify through the argument rejection
return. Require mapping the callback slot only on paths that read it. -/
namespace RegScript.RV64.SailProof

open Verifier

noncomputable section

variable {s : Cpu} {r : Registers} {m : RAM} {domain : Nat → Prop}

open Classical in
def checkedDrive (domain : Nat → Prop) (t : Trace) (m : RAM) : Trace × RAM :=
  if Link.Backed domain t m then t.drive m else (.fault, fun _ => 0)

theorem reads {n p : Nat} (slot : Mapped domain n p) :
    ∀ k m, checkedDrive domain (.read n p k) m =
      checkedDrive domain (k (readLE m n p)) m := by
  intro k m
  unfold checkedDrive
  by_cases ok : Link.Backed domain (k (readLE m n p)) m
  · rw [if_pos (show Link.Backed domain (.read n p k) m from ⟨slot, ok⟩), if_pos ok]
    rfl
  · rw [if_neg (show ¬Link.Backed domain (.read n p k) m from fun h => ok h.2), if_neg ok]

theorem handles (slot : needsAuth r → Mapped domain 8 (r 11+24)) :
    Handles (checkedDrive domain) r where
  store _ _ _ _ _ := rfl
  auth need := reads (slot need)
  tail _ _ _ := by simp [checkedDrive, Link.Backed, Trace.drive]

theorem wrapper (r : Registers) : Preserved r (standaloneArgs r) :=
  (((Preserved.put_reg r 16 _ rfl).trans (.put_reg _ 14 _ rfl)).trans
    (.put_reg _ 15 _ rfl)).trans (.put_reg _ 6 _ rfl)

/-- No trace or instruction-correctness hypothesis. Start at the actual
public entry. All invalid argument paths end at the supplied return
address within 24 instructions and preserve the caller's ABI registers. -/
theorem verifier_reject (entry : Ready s r (ptr 0)) (ram : Covers s m domain)
    (bounds : Bounds (standaloneArgs r))
    (slot : needsAuth (standaloneArgs r) → Mapped domain 8 (r 11+24))
    (bad : invalid (standaloneArgs r) (initial m (standaloneArgs r))) :
    ∃ t regs, Link.Runs text 24 s t ∧ Ready t regs (BitVec.ofNat 64 (r 1)) ∧
      Preserved r regs ∧ regs 10 = 0 ∧ Covers t (initial m (standaloneArgs r)) domain := by
  have gate := entry_with (r := r) (handles (r := standaloneArgs r) slot) m 0 bounds
  obtain ⟨_, returned, memory⟩ := gate.resolve_right (fun live => live.1 bad)
  unfold checkedDrive at returned memory
  split at returned
  · rename_i backed
    rw [if_pos backed] at memory
    have result : Returned r 0 ((linked text (0+24) r).drive m).1 := by
      generalize ((linked text (0+24) r).drive m).1 = trace at *
      cases trace <;> try contradiction
      exact ⟨returned.1, returned.2.1, (wrapper r).trans returned.2.2⟩
    exact verifier_return (fuel := 24) entry ram backed result memory
  · contradiction

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
