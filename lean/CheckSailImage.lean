import RegScript.RVProofs
import RegScript.CSource.Witness.Tests
import ReleaseImage

/-! Load the standalone Sail checks with the Lake verifier modules first.
Compare the imported C guard with the control check in verify_input. -/
namespace RegScript.RV64.SailProof

open Verifier CSource.Witness.Check

/-- Starting after the optional annex, the linked depth, width and
version checks agree with the imported C condition on every control
buffer. A failure returns false using the two saved stack slots. A
success reaches the first instruction after the guard. No empty control
buffer needs a mapped address. Both paths preserve RAM. -/
theorem control_agrees {s : Cpu} {domain : Nat → Prop} {v : Registers}
    {m : RAM} {fuel pc : Nat} (hit : Link.AtPC text domain s fuel 284 v m)
    (locals : Locals) (auth : Authenticate) (len : v 14 = locals.control.length)
    (bytes : ∀ b rest, locals.control = b :: rest →
      v 5 < 2^64 ∧ Mapped domain 1 (v 5) ∧ readLE m 1 (v 5) = b.toNat)
    (room : v 2+464 < 2^64) (stack : Mapped domain 16 (v 2+448))
    (link : readLE m 8 (v 2+456) = address pc) :
    ∃ reject steps u, test locals auth plan.badControl = some reject ∧ steps ≤ 16 ∧
      (if reject then u 10 = 0 ∧ u 2 = v 2+464 ∧ u 8 = readLE m 8 (v 2+448) ∧
          Link.AtPC text domain s (fuel+steps) pc u m
        else Link.AtPC text domain s (fuel+steps) 294 u m) := by
  have depth := control_depth hit
  rw [len] at depth
  by_cases short : locals.control.length ≤ 4097
  · rw [if_pos short] at depth
    have width := control_width depth
    rw [show put (put (put v 13 4096) 13 4097) 17 0 14 = locals.control.length from len] at width
    by_cases aligned : locals.control.length % 32 = 1
    · rw [if_pos aligned] at width
      obtain ⟨b,rest,buf⟩ : ∃ b rest, locals.control = b :: rest := by
        cases h : locals.control with
        | nil => simp [h] at aligned
        | cons b rest => exact ⟨b,rest,rfl⟩
      obtain ⟨fits,mapped,byte⟩ := bytes b rest buf
      have tag := control_version width fits mapped byte
      have eq : b.toNat = 0xdb ↔ b = 0xdb := @UInt8.toNat_inj b 0xdb
      by_cases current : b = 0xdb
      · rw [if_pos (eq.mpr current)] at tag
        refine ⟨false,10,_,?_,by decide,tag⟩
        rw [control, validControl, decide_eq_true short, aligned, buf, current]
        rfl
      rw [if_neg (mt eq.mp current)] at tag
      obtain ⟨u,returned⟩ := control_reject (control_mismatch tag) rfl room stack link
      refine ⟨true,16,u,?_,by decide,returned⟩
      rw [control, validControl, decide_eq_true short, aligned, buf]
      simp [current]
    rw [if_neg aligned] at width
    obtain ⟨u,returned⟩ := control_reject width rfl room stack link
    refine ⟨true,12,u,?_,by decide,returned⟩
    simp [control,validControl,aligned]
  rw [if_neg short] at depth
  obtain ⟨u,returned⟩ := control_reject depth rfl room stack link
  refine ⟨true,9,u,?_,by decide,returned⟩
  simp [control,validControl,short]

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
