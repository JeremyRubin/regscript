import InputReserveAuthenticated

/-! The standalone caller supplies one optional receipt. A failed
  authentication, reservation or entry debit leaves all twenty bytes zero. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t r u : Registers}
  {pc fuel f src len total cost base : Nat} {bs : List UInt8} {v : Option Nat}

variable {p wire : Nat} {ok : Bool}

def ReceiptSafe (base : Nat) (r : Registers) :=
  r 14 = 0 ∨ r 14+20 ≤ base - inputStackDepth ∨ base+512 ≤ r 14

theorem ReceiptSafe.output (safe : ReceiptSafe base r) (bounds : DirectBounds domain base pc r) :
    Output base (r 14) := by
  unfold ReceiptSafe at safe
  exact fun live => ⟨bounds.bounds.receipt, by omega⟩

theorem ReceiptSafe.keep (safe : ReceiptSafe base r) (blank : ZeroReceipt (standaloneArgs r) m)
    (same : ∀ i, (i < base-160 ∨ base+464 ≤ i) → a i = m i) :
    ZeroReceipt (standaloneArgs r) a := by
  apply blank.keep
  change r 14 ≠ 0 → ∀ i, r 14 ≤ i → i < r 14+20 → a i = m i
  unfold ReceiptSafe at safe
  exact fun live i lo hi => same i (by omega)

theorem denied
    (ret : AuthReturn domain base inputBase (standaloneArgs r) m wire false s t)
    (stack : Stack domain base (standaloneArgs r) pc m) :
    Rejected domain s r m base pc := by
  obtain ⟨u, held, zero, hit⟩ := ret.denied stack
  exact ⟨_, u, m, held, zero, hit, fun _ _ => rfl⟩

def Answer (domain : Nat → Prop) (s : Cpu) (r : Registers) (m : RAM) (base : Nat) (ok : Bool) :=
  ∃ fuel cpu t a, Link.Runs text fuel s cpu ∧ Ready cpu t (BitVec.ofNat 64 (r 1)) ∧
    Preserved r t ∧ t 10 = ok.toNat ∧ Covers cpu a domain ∧
    (ok = false → ZeroReceipt (standaloneArgs r) a) ∧
    (r 14 ≠ 0 → ok = true → ∀ i ∈ [0,4,8,12,16],
      readLE a 4 (r 14 + i) = readLE m 4 (base+96 + i))

theorem Rejected.answer (no : Rejected domain s r m base pc)
    (bounds : DirectBounds domain base pc r)
    (safe : ReceiptSafe base r) (blank : ZeroReceipt (standaloneArgs r) m) :
    Answer domain s r m base false := by
  obtain ⟨_, t, a, held, bit, ⟨cpu, run, ready, ram⟩, same⟩ := no
  unfold Answer
  rw [bounds.link]
  exact ⟨_, cpu, t, a, run, ready, held, bit, ram, fun _ => safe.keep blank same, by simp⟩

theorem finish
    (hit : Link.AtPC text domain s fuel (inputBase+209) w m)
    (fixed : Fixed base (standaloneArgs r) w) (verdict : w 10 = ok.toNat)
    (stack : Stack domain base (standaloneArgs r) pc m)
    (bounds : DirectBounds domain base pc r)
    (workspace : readLE m 8 (base+48) = p) (resident : Resident domain base p m)
    (dest : readLE m 8 (base+16) = r 14)
    (safe : ReceiptSafe base r) (blank : ZeroReceipt (standaloneArgs r) m) :
    Answer domain s r m base (workspaceOK m p && ok) := by
  obtain ⟨t, a, held, bit, post, cpu, run, ready, ram⟩ := input_finish.run verifier_image
    hit stack fixed bounds.fits verdict workspace resident dest (safe.output bounds)
  unfold Answer
  rw [bounds.link]
  refine ⟨_, cpu, t, a, run, ready, directPreserved held, bit, ram, ?_, post.words⟩
  intro failed
  exact safe.keep blank (fun _ away => post.keep _ (by omega) (.inr (.inl failed)))

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
