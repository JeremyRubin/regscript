import InputReserveRead

/-! A second count byte is canonical exactly when either count is
  at least eight, or both counts are seven (the escape pair). -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t u : Registers}
  {fuel f src len pos off h n : Nat} {b : UInt8} {bs : List UInt8} {v : Option Nat}

theorem HeaderCode.compactRun (c : HeaderCode code)
    (hit : Link.AtPC text domain s fuel (48+87) w m) (ctx : Constants f w)
    (raw : w 11 = value v) (cap : ∀ n, v = some n → n ≤ 4000000) :
    Parsed domain s f w m (some v) := by
  have step := c.compact rv w
  rw [ctx.sentinel, raw] at step
  refine Parsed.accept (fuel := fuel+1) ?_ raw cap
  cases v with
  | none =>
    rw [if_neg (by simp [value])] at step
    exact hit.then_tail verifier_image (by decide) step
  | some n =>
    have := cap n rfl
    rw [if_pos (show value (some n) ≠ 2^64-1 from show n ≠ 2^64-1 by omega)] at step
    exact hit.then_tail verifier_image (by decide) step

theorem HeaderCode.reloadRun (c : HeaderCode code)
    (hit : Link.AtPC text domain s fuel (48+115) w m) (access : Access domain f src len)
    (ctx : Constants f w) (word : rv.signed 32 (readLE m 4 (f+20)) = value v)
    (cap : ∀ n, v = some n → n ≤ 4000000) :
    Parsed domain s f w m (some v) := by
  have := access.room
  let t := put w 11 (value v)
  have next : Link.AtPC text domain s (fuel+2)
      (if value v = 2^64-1 then 48+88 else 48+117) t m := by
    apply hit.then_segment verifier_image (k := 2) (by decide)
    have body : HeaderCode (loadLinked text 0) := c
    rw [body.reload, ctx.sp, show rv.plus f 20 = f+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => access.mapped k (by omega) (by omega)) rfl ?_
    rw [word, ctx.sentinel]
    split <;> exact Link.Reaches.tail _ _ _ _
  have hold : Held w t := Held.refl.set (.inr rfl)
  cases v with
  | none =>
    rw [if_pos (show value none = 2^64-1 from rfl)] at next
    exact (Parsed.accept (v := none) next rfl cap).before hold Changes.refl
  | some n =>
    have := cap n rfl
    rw [if_neg (show value (some n) ≠ 2^64-1 from show n ≠ 2^64-1 by omega)] at next
    have step := next.then_tail verifier_image (by decide) (c.skip rv t)
    exact (Parsed.accept (v := some n) step rfl cap).before hold Changes.refl

private theorem pair : ∀ x y : Fin 8,
    rv.join (rv.xor x.val 7) (rv.xor y.val 7) = 0 ↔ x.val = 7 ∧ y.val = 7 := by decide +kernel

theorem HeaderCode.canonical (c : HeaderCode code)
    (hit : Link.AtPC text domain s fuel (48+106) w m) (access : Access domain f src len)
    (ctx : Constants f w) (banks : w 27 = h) (bound : 63 ≤ h ∧ h ≤ 127)
    (byte : readLE m 1 (f+54) = n)
    (word : rv.signed 32 (readLE m 4 (f+20)) = value v)
    (cap : ∀ n, v = some n → n ≤ 4000000) :
    Parsed domain s f w m
      (if 7 < h-63 ∨ 8 ≤ n ∨ (h-63 = 7 ∧ n = 7) then some v else none) := by
  have accept {t : Registers} {k} (live : Held w t)
      (ok : Link.AtPC text domain s k (48+115) t m) : Parsed domain s f w m (some v) :=
    (c.reloadRun ok access (ctx.keep live) word cap).before live Changes.refl
  have bank := c.banks rv w
  rw [ctx.seven, banks, show rv.plus h (2^64-63) = h-63 by change (_ + _)%2^64 = _; omega] at bank
  let t := put w 10 (h-63)
  have ht : Held w t := Held.refl.set (.inr rfl)
  dsimp only at bank
  by_cases large : 7 < h-63
  · rw [if_pos (.inl large)]
    rw [if_pos large] at bank
    exact accept ht (hit.then_tail verifier_image (by decide) bank)
  rw [if_neg large] at bank
  have second := hit.then_tail verifier_image (by decide) bank
  let u := put (put t 11 n) 12 8
  have hu : Held w u := (ht.set (.inr rfl)).set (.inr rfl)
  have next : Link.AtPC text domain s (fuel+5) (if n ≥ 8 then 48+115 else 48+111) u m := by
    have := access.room
    apply second.then_segment verifier_image (k := 3) (by decide)
    have body : HeaderCode (loadLinked text 0) := c
    rw [body.routines, show put w 10 (h-63) 2 = f from ctx.sp,
      show rv.plus f 54 = f+54 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => access.mapped k (by omega) (by omega)) byte ?_
    rw [show rv.plus 0 8 = 8 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases many : 8 ≤ n
  · rw [if_pos (.inr (.inl many))]
    rw [if_pos many] at next
    exact accept hu next
  rw [if_neg many] at next
  have esc := c.escape rv u
  rw [show u 10 = h-63 from rfl, show u 11 = n from rfl] at esc
  let z := rv.join (rv.xor (h-63) 7) (rv.xor n 7)
  let x := put (put (put u 10 (rv.xor (h-63) 7)) 11 (rv.xor n 7)) 10 z
  have hx : Held w x := ((hu.set (.inr rfl)).set (.inr rfl)).set (.inr rfl)
  have test : z = 0 ↔ h-63 = 7 ∧ n = 7 := pair ⟨h-63,by omega⟩ ⟨n,by omega⟩
  dsimp only at esc
  by_cases valid : z = 0
  · rw [if_pos (.inr (.inr (test.mp valid)))]
    rw [if_neg (show ¬ z ≠ 0 from fun neq => neq valid)] at esc
    exact accept hx (next.then_tail verifier_image (by decide) esc)
  rw [if_neg (by omega)]
  rw [if_pos valid] at esc
  exact Parsed.reject (next.then_tail verifier_image (by decide) esc) hx Changes.refl

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
