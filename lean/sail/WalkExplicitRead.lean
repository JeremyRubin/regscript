import WalkExplicitSetup

/-! The two calls to rs_uleb32 write separate scratch words. They
  preserve the bank array, committed cursor IDs and loop registers. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {raw cap cursors width stride count : Nat}

def bankWords (xs : ReleaseDirectory.Wire) : Option (Nat × Nat × ReleaseDirectory.Wire) := do
  let (raw,xs) ← RegScript.Header.readU32 xs
  let (cap,xs) ← RegScript.Header.readU32 xs
  return (raw,cap,xs)

def BankScratch (v : Registers) (a m : RAM) :=
  ∀ k, (k < v 2+10080 ∨ v 2+10088 ≤ k) →
    (k < v 2+10560 ∨ v 2+10564 ≤ k) → (k < v 2+18392 ∨ v 2+18396 ≤ k) → a k = m k

theorem BankScratch.writes (scratch : BankScratch v a m) : BankWrites v a m :=
  fun k _ _ p c s => scratch k p c s

def BankRead (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v w : Registers)
    (m : RAM) (site origin len : Nat) (parsed : Option (Nat × Nat × ReleaseDirectory.Wire)) :=
  ∃ steps t a, Link.AtPC text domain s steps (if parsed.isSome then site-243 else site+135) t a ∧
    Restores w t ∧ BankScratch v a m ∧ ∀ raw cap xs, parsed = some (raw,cap,xs) →
      readLE a 4 (v 2+10560) = raw ∧ readLE a 4 (v 2+18392) = cap ∧
      FieldReader v a origin len xs

theorem HeaderCode.bankWords (code : HeaderCode text site) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-261) w m)
    (sp : w 2 = v 2) (input : FieldReader v m origin len xs) :
    BankRead text domain s v w m site origin len (Preflight.bankWords xs) := by
  obtain ⟨_, _, calls, uleb, octet⟩ := code.calls
  obtain ⟨_, _, _, step, same, first⟩ := calls.read code.image uleb octet
    bounds sp input (piece := .bank) hit
  have wrote : BankScratch v _ m := fun k p c _ => first.writes k p c
  change Link.AtPC _ _ _ _ (if (RegScript.Header.readU32 xs).isSome then site-252 else site+135) _ _ at step
  unfold Preflight.bankWords
  cases one : RegScript.Header.readU32 xs with
  | none =>
    rw [one] at step
    exact ⟨_, _, _, step, same, wrote, by intro _ _ _ h; cases h⟩
  | some pair =>
    obtain ⟨raw,ys⟩ := pair
    rw [one] at step
    obtain ⟨rest, stored⟩ := first.success raw ys one
    obtain ⟨_, _, _, next, keep, second⟩ := calls.read code.image uleb octet
      bounds ((same 2 (by decide) rfl).trans sp) rest (piece := .capacity) step
    have both : BankScratch v _ m :=
      fun k p c d => (second.writes k p d).trans (wrote k p c d)
    change Link.AtPC _ _ _ _ (if (RegScript.Header.readU32 ys).isSome then site-243 else site+135) _ _ at next
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases two : RegScript.Header.readU32 ys with
    | none =>
      rw [two] at next
      exact ⟨_, _, _, next, composeSaved same keep, both, by intro _ _ _ h; cases h⟩
    | some pair =>
      obtain ⟨cap,tail⟩ := pair
      rw [two] at next
      obtain ⟨reader, loaded⟩ := second.success cap tail two
      refine ⟨_, _, _, next, composeSaved same keep, both, ?_⟩
      intro _ _ _ eq
      cases eq
      refine ⟨(read_same _ _ ?_).trans stored, loaded, reader⟩
      intro k lo hi
      exact second.writes k (by omega) (show k < v 2+18392 ∨ v 2+18396 ≤ k by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
