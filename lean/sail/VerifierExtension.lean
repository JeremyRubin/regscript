import VerifierFetch
import RegScript.RV.Verifier.Extension

/-! Transfer the two walk-step extension calls to the generated Sail
semantics, including their common return decision. -/
namespace RegScript.RV64.SailProof

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}

theorem extension_direct (header : v 14 < 256) (scan : v 11 < 2^64) (reader : v 12 < 2^64)
    (op : directExtension (v 14))
    (entry : Ready s v (ptr (walkStep+65))) (ram : Covers s m domain) :
    ∃ n t, ExtensionArgs t (v 10) (v 12) (v 14) (v 14 % 16) (v 11) ∧
      Link.AtPC text domain s n extensionPC t m := by
  obtain ⟨n, t, path, args⟩ := extension_header v header scan reader op
  have positive : 0 < n := by
    cases n with
    | zero =>
      rw [runSegment] at path
      exact False.elim ((by decide : address (walkStep+65) ≠ address extensionPC)
        (Trace.tail.inj path).1)
    | succ n => exact Nat.succ_pos n
  refine ⟨n, t, args, verifier_image.segment positive entry ram ?_⟩
  change Link.Reaches domain (runSegment code rv n (walkStep+65) v) m _
  rw [path]
  exact ⟨trivial, rfl⟩

theorem extension_selector (op : v 12 = 0x30 ∨ v 12 = 0x32)
    (machine : v 19 < 2^64) (reader : v 18 < 2^64) (dst : v 9 < 2^64) (scan : v 8 < 2^64)
    (entry : Ready s v (ptr (walkStep+253))) (ram : Covers s m domain) :
    ∃ t, ExtensionArgs t (v 19) (v 18) (v 12) (v 9) (v 8) ∧
      Link.AtPC text domain s 10 extensionPC t m := by
  obtain ⟨t, path, args⟩ := extension_policy v op machine reader dst scan
  refine ⟨t, args, verifier_image.segment (by decide) entry ram ?_⟩
  change Link.Reaches domain (runSegment code rv 10 (walkStep+253) v) m _
  rw [path]
  exact ⟨trivial, rfl⟩

theorem extension_return (entry : Ready s v (ptr (walkStep+144))) (ram : Covers s m domain) :
    ∃ t, t 10 = (if v 10 = 1 then 3 else v 10) ∧
      Link.AtPC text domain s 3 (walkStep+160) t m := by
  obtain ⟨t, path, result⟩ := extension_result v
  refine ⟨t, result, verifier_image.segment (by decide) entry ram ?_⟩
  change Link.Reaches domain (runSegment code rv 3 (walkStep+144) v) m _
  rw [path]
  exact ⟨trivial, rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
