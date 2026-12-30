import VerifierFetch
import RegScript.RV.Verifier.Markers
import RegScript.RV.Verifier.Schnorr

/-! Internal decisions in the linked verifier. The entry state names
the registers that earlier parts of the handler must have established.
A callback failure requires no mapping for a signature result. -/
namespace RegScript.RV64.SailProof

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}

private theorem result_load {t : Trace} {dest a value : Nat} {after : Registers}
    (mapped : Mapped domain 1 a) (read : readLE m 1 a = value)
    (path : t.reaches [.read 1 a value] (fun result => result = .tail dest after)) :
    Link.Reaches domain t m ⟨dest, after, m⟩ := by
  have ok : consistent [.read 1 a value] m := ⟨read, trivial⟩
  obtain ⟨done, memory⟩ := reaches_drive path ok
  refine ⟨Link.Backed.of_reaches path ok ?_, Prod.ext done memory⟩
  intro n addr x event
  simp only [List.mem_singleton, Event.read.injEq] at event
  obtain ⟨rfl, rfl, rfl⟩ := event
  exact mapped

theorem timelock_success {header : Nat} (marker : header = 0x5a ∨ header = 0x5b)
    (byte : v 14 = header) (low : v 8 = header % 16)
    (entry : Ready s v (ptr (walkHeader+127))) (ram : Covers s m domain) :
    ∃ t, t 10 = 2 ∧ Link.AtPC text domain s 10 (walkHeader+391) t m := by
  obtain ⟨t, path, result⟩ := timelock_markers v header marker byte low
  refine ⟨t, result, verifier_image.segment (by decide) entry ram ?_⟩
  change Link.Reaches domain (runSegment code rv 10 (walkHeader+127) v) m _
  rw [path]
  exact ⟨trivial, rfl⟩

theorem schnorr_failed (failed : v 10 = 0)
    (entry : Ready s v (ptr (Schnorr.policy+957))) (ram : Covers s m domain) :
    Link.AtPC text domain s 1 (Schnorr.policy+849) v m := by
  refine verifier_image.segment (by decide) entry ram ?_
  change Link.Reaches domain (runSegment code rv 1 (Schnorr.policy+957) v) m _
  rw [Schnorr.unavailable v failed]
  exact ⟨trivial, rfl⟩

set_option maxRecDepth 65536 in
theorem schnorr_literal {expected valid : Bool} (selector : v 9 = 14 + expected.toNat)
    (entry : Ready s v (ptr (Schnorr.policy+1066))) (ram : Covers s m domain)
    (mapped : Mapped domain 1 (rv.plus (v 2) 543))
    (value : readLE m 1 (rv.plus (v 2) 543) = valid.toNat) :
    Link.AtPC text domain s 5 (Schnorr.policy+849) (put v 10 (expected == valid).toNat) m := by
  refine verifier_image.segment (by decide) entry ram ?_
  refine result_load (t := runSegment code rv 5 (Schnorr.policy+1066) v) mapped value ?_
  exact Schnorr.literal v expected valid selector

theorem schnorr_word (entry : Ready s v (ptr (Schnorr.policy+995))) (ram : Covers s m domain) :
    Link.AtPC text domain s 4 (Schnorr.policy+849) (put v 10 (if v 10 = v 12 then 1 else 0)) m := by
  refine verifier_image.segment (by decide) entry ram ?_
  change Link.Reaches domain (runSegment code rv 4 (Schnorr.policy+995) v) m _
  rw [Schnorr.register_compare]
  exact ⟨trivial, rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
