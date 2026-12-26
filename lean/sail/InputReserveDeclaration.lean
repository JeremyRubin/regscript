import InputReserveCounts

/-! The optional declared contribution is a bounded ULEB32. Read its
  word and enforce the cap before selecting compact or extended counts. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t u : Registers}
  {fuel f src len pos off h n : Nat} {b : UInt8} {bs : List UInt8} {v : Option Nat}

private theorem capped (n : Nat) : rv.signed 32 n ≤ 4000000 ↔ n ≤ 4000000 := by
  change sx 32 n ≤ 4000000 ↔ n ≤ 4000000
  unfold sx
  split <;> omega

theorem HeaderCode.declaration (c : HeaderCode code)
    (hit : Link.AtPC text domain s fuel (48+91) w m)
    (access : Access domain f src len) (ctx : Constants f w)
    (tag : readLE m 1 (f+55) = b.toNat) (rd : OperandReader (f+24) src len m bs) :
    Parsed domain s f w m (RVReserve.declared (b.toNat%128) (bs.map UInt8.toFin)) := by
  obtain ⟨t, a, back, held, changes, saved, bit, valid⟩ := c.wordArgs.word c.wordCall hit access ctx.sp rd
  have test := c.wordOK rv t
  have live := ctx.keep held
  cases parsed : RegScript.Header.readU32 (bs.map UInt8.toFin) with
  | none =>
    have zero : t 10 = 0 := by rw [bit, OperandReader.word32, parsed]; rfl
    rw [if_pos zero] at test
    rw [show RVReserve.declared (b.toNat%128) (bs.map UInt8.toFin) = none by
      simp [RVReserve.declared, parsed]]
    exact Parsed.reject (back.then_tail verifier_image (by decide) test) held changes
  | some pair =>
    obtain ⟨n, tail⟩ := pair
    have one : t 10 = 1 := by rw [bit, OperandReader.word32, parsed]; rfl
    rw [if_neg (by omega)] at test
    have next := back.then_tail verifier_image (by decide) test
    obtain ⟨reader, word⟩ := valid n (tail.map UInt8.ofFin) (by rw [OperandReader.word32, parsed]; rfl)
    have := access.room
    have post : Link.AtPC text domain s (fuel+61)
        (if 4000000 < rv.signed 32 n then 48+26 else 48+98)
        (put t 11 (rv.signed 32 n)) a := by
      apply next.then_segment verifier_image (k := 2) (by decide)
      have body : HeaderCode (loadLinked text 0) := c
      rw [body.contribution, live.sp, show rv.plus f 20 = f+20 from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi => access.mapped k (by omega) (by omega)) word ?_
      rw [live.limit]
      dsimp only
      split <;> exact Link.Reaches.tail _ _ _ _
    by_cases cap : n ≤ 4000000
    · have sign : rv.signed 32 n = n := if_pos (by omega : n < 2^(32-1))
      rw [sign, if_neg (by omega)] at post
      have small : n ≤ Compute.blockLimit := cap
      rw [show RVReserve.declared (b.toNat%128) (bs.map UInt8.toFin) =
        RVReserve.counts (b.toNat%128) (some n) tail by simp [RVReserve.declared, parsed, small]]
      have run := c.declaredRun post access (live.keep (Held.refl.set (.inr rfl)))
        (saved.trans tag) reader word rfl cap
      have id : (tail.map UInt8.ofFin).map UInt8.toFin = tail := by
        rw [List.map_map]; exact List.map_id _
      rw [id] at run
      exact run.before (held.set (.inr rfl)) changes
    have high : 4000000 < rv.signed 32 n := Nat.lt_of_not_ge (mt (capped n).mp cap)
    rw [if_pos high] at post
    have large : ¬ n ≤ Compute.blockLimit := cap
    rw [show RVReserve.declared (b.toNat%128) (bs.map UInt8.toFin) = none by
      simp [RVReserve.declared, parsed, large]]
    exact Parsed.reject post (held.set (.inr rfl)) changes

private theorem negative : ∀ b : Compute.Byte,
    rv.signedKey (rv.left b.val 56) < rv.signedKey 0 ↔ ¬ b.val < 128 := by decide +kernel

theorem HeaderCode.tagRun (c : HeaderCode code)
    (hit : Link.AtPC text domain s fuel (48+80) w m) (access : Access domain f src len)
    (ctx : Constants f w) (tag : readLE m 1 (f+55) = b.toNat)
    (rd : OperandReader (f+24) src len m bs) :
    Parsed domain s f w m (RVReserve.amount ((b::bs).map UInt8.toFin)) := by
  have := access.room
  have := access.apart
  let t := put (put (put w 10 b.toNat) 11 (2^64-1)) 12 (rv.left b.toNat 56)
  let a := storeLE m 4 (f+20) (2^32-1)
  have next : Link.AtPC text domain s (fuel+5) (if ¬ b.toNat < 128 then 48+91 else 48+85) t a := by
    apply hit.then_segment verifier_image (k := 5) (by decide)
    have body : HeaderCode (loadLinked text 0) := c
    rw [body.tag, ctx.sp, show rv.plus f 55 = f+55 from Nat.mod_eq_of_lt (by omega),
      show rv.plus f 20 = f+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => access.mapped k (by omega) (by omega)) tag ?_
    refine Link.Reaches.store rfl ?_
    have bit : rv.signedKey (rv.left b.toNat 56) < rv.signedKey 0 ↔ ¬ b.toNat < 128 := negative b.toFin
    simp only [bit]
    split <;> exact Link.Reaches.tail _ _ _ _
  have hold : Held w t := ((Held.refl.set (.inr rfl)).set (.inr rfl)).set (.inr rfl)
  have same : Changes f m a := fun i hi => store_outside _ _ _ _ _ (by omega)
  have reader : OperandReader (f+24) src len a bs :=
    rd.keep (fun i hi => store_outside _ _ _ _ _ (by omega))
  rw [List.map_cons, RVReserve.amount_eq, show b.toFin.val = b.toNat from rfl]
  apply Parsed.before (t := t) (a := a) _ hold same
  by_cases low : b.toNat < 128
  · rw [if_pos low]
    rw [if_neg (show ¬ ¬ b.toNat < 128 from fun neq => neq low)] at next
    exact c.defaultRun (b := b) next access (ctx.keep hold) rfl rfl reader
      (read_store _ _ _ _ (by decide))
  rw [if_neg low]
  rw [if_pos low] at next
  exact c.declaration (b := b) next access (ctx.keep hold)
    ((read_disjoint _ _ _ _ _ _ (by omega)).trans tag) reader

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
