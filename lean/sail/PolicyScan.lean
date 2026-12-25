import PolicyCurve

/-! For every selector, run the linked scan_policy from entry to the
  caller's PC. The reference frame includes the already consumed kind. -/
namespace RegScript.RV64.SailProof.Policy

open Verifier Base CSource.ReleaseFrame

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Scanner (text bytes : List Nat) (addr start byte compact take : Nat) : Prop where
  entry : Entry (loadLinked text 0) start
  table : ∀ {domain m}, Link.Rodata domain addr bytes m → Table domain start m
  tail : Skip text start take
  literal : Literal text start compact
  curve : Curve text start byte compact

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {m a : RAM} {text bytes : List Nat} {bs : List UInt8} {kind : UInt8}
variable {addr byte compact take : Nat}

theorem Scanner.run (code : Scanner text bytes addr start byte compact take)
    (hit : Link.AtPC text domain s fuel start v m)
    (r : Resources domain v p len pc) (input : OperandReader (v 10) p len m bs)
    (arg : v 11 = kind.toNat) (rom : Link.Rodata domain addr bytes m)
    (safe : 0x1b19c ≤ base v ∨ v 2 ≤ 0x1b0e0) :
    Done text domain s v pc p len m (Wire.CPolicyFrame.framed (scanPolicyFormat kind).toNat kind bs) := by
  obtain ⟨_, w, h, rd, status, zero, step⟩ := code.entry.run code.tail.image hit r arg
    ((code.table rom).saved r safe)
  have data := r.input input
  rcases formats kind with fixed | literal | curve | marker
  · exact code.tail.fixed step h r data rd zero fixed
  · rw [literal] at step ⊢
    exact code.literal.run code.tail step h r data rd
  · rw [curve] at step ⊢
    exact code.curve.run code.tail step h r data rd
  rw [marker] at step ⊢
  exact code.tail.finish step h r status

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Policy
