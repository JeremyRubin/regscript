import VerifierFetch
import RegScript.RV.Verifier.Extension

/-! Transfer the three walk-step extension calls to the generated Sail
semantics, including their common return decision. -/
namespace RegScript.RV64.SailProof

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}

theorem extension_direct (header : v 15 < 256) (scan : v 11 < 2^64) (reader : v 12 < 2^64)
    (op : directExtension (v 15))
    (entry : Ready s v (ptr (walkStep+67))) (ram : Covers s m domain) :
    ∃ n t, ExtensionArgs t (v 10) (v 12) (v 15) (v 15 % 16) (v 11) ∧
      Link.AtPC text domain s n extensionPC t m := by
  obtain ⟨n, t, path, args⟩ := extension_header v header scan reader op
  have positive : 0 < n := by
    cases n with
    | zero =>
      rw [runSegment] at path
      exact False.elim ((by decide : address (walkStep+67) ≠ address extensionPC)
        (Trace.tail.inj path).1)
    | succ n => exact Nat.succ_pos n
  refine ⟨n, t, args, verifier_image.segment positive entry ram ?_⟩
  change Link.Reaches domain (runSegment code rv n (walkStep+67) v) m _
  rw [path]
  exact ⟨trivial, rfl⟩

theorem extension_selector (op : v 14 = 0x32)
    (reader : v 9 < 2^64) (scan : v 8 < 2^64)
    (entry : Ready s v (ptr (walkStep+256))) (ram : Covers s m domain) :
    ∃ t, ExtensionArgs t (v 10) (v 9) (v 14) (v 13) (v 8) ∧
      Link.AtPC text domain s 8 extensionPC t m := by
  obtain ⟨t, path, args⟩ := extension_policy v op reader scan
  refine ⟨t, args, verifier_image.segment (by decide) entry ram ?_⟩
  change Link.Reaches domain (runSegment code rv 8 (walkStep+256) v) m _
  rw [path]
  exact ⟨trivial, rfl⟩

theorem extension_field (op : v 9 ≤ 79)
    (reader : v 12 < 2^64) (scan : v 8 < 2^64)
    (entry : Ready s v (ptr (walkStep+424))) (ram : Covers s m domain) :
    ∃ t, ExtensionArgs t (v 10) (v 12) (v 9) (v 13) (v 8) ∧
      Link.AtPC text domain s 8 extensionPC t m := by
  obtain ⟨t, path, args⟩ := extension_txget v op reader scan
  refine ⟨t, args, verifier_image.segment (by decide) entry ram ?_⟩
  change Link.Reaches domain (runSegment code rv 8 (walkStep+424) v) m _
  rw [path]
  exact ⟨trivial, rfl⟩

theorem extension_return (entry : Ready s v (ptr (walkStep+154))) (ram : Covers s m domain) :
    ∃ t, t 10 = (if v 10 = 1 then 3 else v 10) ∧
      Link.AtPC text domain s 3 (walkStep+170) t m := by
  obtain ⟨t, path, result⟩ := extension_result v
  refine ⟨t, result, verifier_image.segment (by decide) entry ram ?_⟩
  change Link.Reaches domain (runSegment code rv 3 (walkStep+154) v) m _
  rw [path]
  exact ⟨trivial, rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
