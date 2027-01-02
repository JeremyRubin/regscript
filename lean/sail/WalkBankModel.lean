import WalkBankCode

/-! Only the unread suffix of a bank operation is visible to preflight.
  Project the release grammar onto that suffix for each operand shape. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Bank

abbrev Bytes := List UInt8

def frame (wire : Bytes) (tail : Option Bytes) : Option Wire.Frame :=
  tail.map fun rest => .op (wire.take (wire.length-rest.length)) rest

def relative (banks : Bytes) (id : Nat) (bs : Bytes) : Option Bytes := do
  let (selector, rest) ← ReleaseBatch.u32 bs
  let (_, rest) ← ReleaseBatch.u32 rest
  if selector ≠ 0 ∧ banks[(selector-1)/2]? = some id.toUInt8 then some rest else none

def extension (banks : Bytes) (id : Nat) (age : UInt8) (bs : Bytes) : Option Bytes :=
  if 240 ≤ age.toNat ∧ age.toNat ≤ 247 then bs.tail?
  else if age = 248 then relative banks id bs
  else if age = 255 then (ReleaseBatch.u32 bs).map Prod.snd
  else some bs

def body (banks : Bytes) (k : UInt8) (id : Nat) (bs : Bytes) : Option Bytes :=
  if k.toNat / 16 = 4 ∨ k = 160 ∨ k = 166 then
    match bs with
    | [] => none
    | age::rest => extension banks id age rest
  else some bs

def parse (banks : Bytes) (b k : UInt8) (bs : Bytes) : Option Bytes :=
  if b.toNat % 16 = 15 then none
  else if k.toNat < 160 then body banks k (k.toNat % 16) bs
  else match bs with
    | [] => none
    | x::rest => body banks k x.toNat rest

variable {domain : Nat → Prop} {v u w t : Registers} {pc p len start site byte take word cursor fuel : Nat}
  {m a z : RAM} {s : Cpu} {text : List Nat} {bs banks wire : List UInt8} {b k age : UInt8}
  {d id dst selector arg : Nat}

private theorem body_eq :
    (ReleaseControl.bankBody banks dst k.toNat id bs ReleaseBatch.u32).map (·.physical wire) =
      frame wire (body banks k id bs) := by
  have eq : (k.toNat / 16 == 4 || (k.toNat == 160 || k.toNat == 166)) = true ↔
      k.toNat / 16 = 4 ∨ k = 160 ∨ k = 166 :=
    (show ∀ i : Fin 256, (i.val / 16 == 4 || (i.val == 160 || i.val == 166)) = true ↔
      i.val / 16 = 4 ∨ UInt8.ofFin i = 160 ∨ UInt8.ofFin i = 166 by decide +kernel) k.toFin
  unfold ReleaseControl.bankBody body
  simp only [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at eq ⊢
  simp only [eq]
  split
  · cases bs with
    | nil => rfl
    | cons age rest =>
      unfold extension
      by_cases small : 240 ≤ age.toNat ∧ age.toNat ≤ 247
      · simp only [small]
        cases rest <;> rfl
      simp only [small, ↓reduceIte]
      by_cases rel : age = 248
      · simp only [rel, ↓reduceIte, relative]
        cases first : ReleaseBatch.u32 rest with
        | none => rfl
        | some x =>
          obtain ⟨sel, tail⟩ := x
          simp only [Option.bind_eq_bind, Option.bind]
          cases second : ReleaseBatch.u32 tail with
          | none => rfl
          | some y =>
            obtain ⟨arg, final⟩ := y
            by_cases bound : sel ≠ 0 ∧ banks[(sel-1)/2]? = some id.toUInt8 <;>
              simp [guard, bound, frame, ReleaseControl.Frame.physical] <;> rfl
      simp only [rel, ↓reduceIte]
      by_cases far : age = 255
      · simp only [far, ↓reduceIte]
        cases ReleaseBatch.u32 rest <;> rfl
      simp only [far, ↓reduceIte]
      rfl
  rfl

theorem physical (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (family : b.toNat / 16 = 11) (go : PackedPolicy.target k = 565) :
    ReleaseRange.physical ReleaseControl.frame dir current depth b (k::bs) = frame (k::bs) (parse dir.cursorBanks b k bs) := by
  obtain ⟨_, c, d, e, branch⟩ := no_control (b := b) (by rw [family]; decide)
  have facts : ReleaseControl.policyMarker k.toNat = false ∧ 64 ≤ k.toNat ∧ k.toNat ≤ 166 :=
    (show ∀ i : Fin 256, PackedPolicy.target (UInt8.ofFin i) = 565 →
      ReleaseControl.policyMarker i.val = false ∧ 64 ≤ i.val ∧ i.val ≤ 166 by decide +kernel)
      k.toFin go
  have raw : ReleaseControl.frame dir current depth b (k::bs) =
      ReleaseControl.bankFrame dir.cursorBanks (b.toNat % 16) k.toNat bs := by
    simp [ReleaseControl.frame, family, c, d, e, branch, facts.1, facts.2.1, facts.2.2]
  rw [ReleaseRange.physical, raw]
  unfold parse ReleaseControl.bankFrame
  by_cases bad : b.toNat % 16 = 15
  · rw [bad]; rfl
  have good : b.toNat % 16 < 15 := by omega
  simp only [bad, good, guard, ↓reduceIte, pure, bind, Option.bind]
  by_cases short : k.toNat < 160
  · simp only [short, show ¬ k.toNat ≥ 160 by omega, ↓reduceIte]
    exact body_eq
  simp only [short, show k.toNat ≥ 160 by omega, ↓reduceIte]
  cases bs with
  | nil => rfl
  | cons x xs => exact body_eq

end Bank

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
