import InputReserveExtended

/-! Dispatch on the packed header and handle the extended count byte
  with the actual linked reader. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t u : Registers}
  {fuel f src len pos off h n : Nat} {b : UInt8} {bs : List UInt8} {v : Option Nat}

theorem HeaderCode.extended (c : HeaderCode code)
    (hit : Link.AtPC text domain s fuel (48+101) w m) (access : Access domain f src len)
    (ctx : Constants f w) (banks : w 27 = h) (bound : 63 ≤ h ∧ h ≤ 127)
    (rd : OperandReader (f+24) src len m bs)
    (word : rv.signed 32 (readLE m 4 (f+20)) = value v)
    (cap : ∀ n, v = some n → n ≤ 4000000) :
    Parsed domain s f w m (RVReserve.counts h v (bs.map UInt8.toFin)) := by
  unfold RVReserve.counts
  rw [if_neg (by omega)]
  cases bs with
  | nil =>
    exact c.extraArgs.empty c.extraCall c.extraOK hit access ctx.sp rd
  | cons b tail =>
    obtain ⟨t, a, next, held, reg, changes, _, byte, saved⟩ :=
      c.extraArgs.byte c.extraCall c.extraOK hit access ctx.sp rd (by decide)
    rw [← saved] at word
    exact (c.canonical next access (ctx.keep held) (reg.trans banks) bound byte word cap).before
      held changes

theorem HeaderCode.defaultRun (c : HeaderCode code)
    (hit : Link.AtPC text domain s fuel (48+85) w m) (access : Access domain f src len)
    (ctx : Constants f w) (tag : w 10 = b.toNat) (raw : w 11 = 2^64-1)
    (rd : OperandReader (f+24) src len m bs)
    (word : readLE m 4 (f+20) = 2^32-1) :
    Parsed domain s f w m (RVReserve.counts (b.toNat%128) none (bs.map UInt8.toFin)) := by
  have low := c.low rv w
  rw [tag, ctx.cut, show rv.mask b.toNat 127 = b.toNat%128 from Nat.and_two_pow_sub_one_eq_mod _ 7] at low
  dsimp only at low
  have live : Held w (put w 27 (b.toNat%128)) := Held.refl.set (.inl rfl)
  by_cases big : b.toNat%128 ≥ 63
  · rw [if_pos big] at low
    have next := hit.then_tail verifier_image (by decide) low
    exact (c.extended (h := b.toNat%128) (v := none) next access (ctx.keep live) rfl ⟨big, by omega⟩ rd
      (by rw [word]; rfl) (by simp)).before live Changes.refl
  rw [if_neg big] at low
  unfold RVReserve.counts
  rw [if_pos (by omega)]
  have next := hit.then_tail verifier_image (by decide) low
  exact (c.compactRun (v := none) next (ctx.keep live) raw (by simp)).before live Changes.refl

theorem HeaderCode.declaredRun (c : HeaderCode code)
    (hit : Link.AtPC text domain s fuel (48+98) w m) (access : Access domain f src len)
    (ctx : Constants f w) (tag : readLE m 1 (f+55) = b.toNat)
    (rd : OperandReader (f+24) src len m bs)
    (word : readLE m 4 (f+20) = n) (raw : w 11 = n) (cap : n ≤ 4000000) :
    Parsed domain s f w m (RVReserve.counts (b.toNat%128) (some n) (bs.map UInt8.toFin)) := by
  have := access.room
  let t := put (put w 10 b.toNat) 27 (b.toNat%128)
  have next : Link.AtPC text domain s (fuel+3)
      (if b.toNat%128 < 63 then 48+87 else 48+101) t m := by
    apply hit.then_segment verifier_image (k := 3) (by decide)
    have body : HeaderCode (loadLinked text 0) := c
    rw [body.high, ctx.sp, show rv.plus f 55 = f+55 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => access.mapped k (by omega) (by omega)) tag ?_
    rw [ctx.cut, show rv.mask b.toNat 127 = b.toNat%128 from Nat.and_two_pow_sub_one_eq_mod _ 7]
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Held w t := (Held.refl.set (.inr rfl)).set (.inl rfl)
  have small : ∀ x, some n = some x → x ≤ 4000000 := by intro x eq; cases eq; exact cap
  by_cases short : b.toNat%128 < 63
  · rw [if_pos short] at next
    unfold RVReserve.counts
    rw [if_pos short]
    exact (c.compactRun (v := some n) next (ctx.keep held) raw small).before held Changes.refl
  rw [if_neg short] at next
  have load : rv.signed 32 (readLE m 4 (f+20)) = value (some n) := by
    rw [word]
    exact if_pos (by omega : n < 2^(32-1))
  exact (c.extended (h := b.toNat%128) next access (ctx.keep held) rfl ⟨by omega, by omega⟩ rd load small).before
    held Changes.refl

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
