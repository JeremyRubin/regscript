import InputReserveHeaderCode
import VerifierOperandReader
import VerifierOperandWord
import RegScript.RV.Reserve.Counts

/-! Only the reader, tag, count, and contribution may change before
  the charge is selected. The saved-register area begins at byte 56. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t u : Registers}
  {fuel f src len pos off h n : Nat} {b : UInt8} {bs : List UInt8} {v : Option Nat}

structure Access (domain : Nat → Prop) (f src len : Nat) : Prop where
  room : f+160 < 2^64
  mapped : Mapped domain 160 f
  code : Mapped domain len src
  apart : src+len ≤ f ∨ f+160 ≤ src

def Changes (f : Nat) (m a : RAM) := ∀ i, i < f+20 ∨ f+56 ≤ i → a i = m i

theorem Changes.refl : Changes f m m := fun _ _ => rfl

theorem Changes.trans (first : Changes f m a) (last : Changes f a z) :
    Changes f m z := fun i hi => (last i hi).trans (first i hi)

def Held (w t : Registers) := ∀ i, i ≠ 1 → i ≠ 27 → volatile i = false → t i = w i

theorem Held.refl : Held w w := fun _ _ _ _ => rfl

theorem Held.trans (first : Held w t) (last : Held t u) : Held w u :=
  fun i h1 h27 quiet => (last i h1 h27 quiet).trans (first i h1 h27 quiet)

theorem Held.set {d v : Nat} (same : Held w t) (ok : d = 27 ∨ volatile d = true) :
    Held w (put t d v) := by
  intro i h1 h27 quiet
  rw [put, if_neg (show i ≠ d by rintro rfl; simp [h27,quiet] at ok)]
  exact same i h1 h27 quiet

structure Constants (f : Nat) (w : Registers) : Prop where
  sp : w 2 = f
  cut : w 22 = 63
  sentinel : w 23 = 2^64-1
  seven : w 24 = 7
  limit : w 25 = 4000000

theorem Constants.keep (h : Constants f w) (same : Held w t) : Constants f t := by
  constructor <;> rw [same _ (by decide) (by decide) rfl]
  all_goals first | exact h.sp | exact h.cut | exact h.sentinel | exact h.seven | exact h.limit

def value (v : Option Nat) := v.getD (2^64-1)

def selected : Option (Option Nat) → Nat
  | none => 48+26
  | some none => 48+88
  | some (some _) => 48+89

def Parsed (domain : Nat → Prop) (s : Cpu) (f : Nat) (w : Registers) (m : RAM)
    (answer : Option (Option Nat)) :=
  ∃ k t a, Link.AtPC text domain s k (selected answer) t a ∧ Held w t ∧ Changes f m a ∧
    ∀ v, answer = some v → t 11 = value v ∧ ∀ n, v = some n → n ≤ 4000000

theorem Parsed.before {answer} (post : Parsed domain s f t a answer)
    (same : Held w t) (changes : Changes f m a) : Parsed domain s f w m answer := by
  obtain ⟨k, u, z, hit, hold, kept, val⟩ := post
  exact ⟨k, u, z, hit, same.trans hold, changes.trans kept, val⟩

theorem Parsed.reject (hit : Link.AtPC text domain s fuel (48+26) t a)
    (same : Held w t) (changes : Changes f m a) : Parsed domain s f w m none :=
  ⟨fuel, t, a, hit, same, changes, by simp⟩

theorem Parsed.accept (hit : Link.AtPC text domain s fuel (selected (some v)) w m)
    (raw : w 11 = value v) (cap : ∀ n, v = some n → n ≤ 4000000) :
    Parsed domain s f w m (some v) :=
  ⟨fuel, w, m, hit, Held.refl, Changes.refl, fun _ eq => Option.some.inj eq ▸ And.intro raw cap⟩

theorem readAt.launch {target : Nat}
    (args : readAt code pos off) (call : Replay.callTarget code (pos+2) = some (address target))
    (hit : Link.AtPC text domain s fuel pos w m) :
    Link.AtPC text domain s (fuel+4) target (put (destination rv w off) 1 (address (pos+4))) m := by
  have first := hit.then_tail verifier_image (by decide) (args rv w)
  exact first.then_tail verifier_image (by decide) (Replay.direct_call call _)

theorem readHeld (same : Preserved (put (destination rv w off) 1 (address pos)) t)
    (i : Nat) (other : i ≠ 1) (quiet : volatile i = false) : t i = w i := by
  have free : i ≠ 10 ∧ i ≠ 11 := by simp [volatile] at quiet; omega
  rw [same i quiet]
  simp only [destination, put, other, free, ↓reduceIte]

theorem Access.rd (h : Access domain f src len) : Mapped domain 24 (f+24) :=
  fun i lo hi => h.mapped i (by omega) (by omega)

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
