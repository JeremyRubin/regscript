import ExecPolicyNumberFold

/-! Register and bank numbers require an eight-byte source.
  The zero-literal selectors bypass loads regardless of span
  length. Other selectors fold the bytes as an unsigned word. -/
namespace RegScript.RV64.SailProof.PolicyOp.Number

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t : Registers} {m : RAM} {s : Cpu} {text : List Nat}
  {pc policy fuel i : Nat} {side : Bool} {sel : UInt8} {xs : Bytes}

theorem selector (sel : UInt8) :
    (rv.signedKey (srai (rv.left sel.toNat 56) 56) < rv.signedKey 64 ↔
      ¬ (64 ≤ sel.toNat ∧ sel.toNat < 128)) ∧
    (rv.mask sel.toNat 240 = 32 ↔ 32 ≤ sel.toNat ∧ sel.toNat < 48) :=
  (show ∀ i : Fin 256,
    (rv.signedKey (srai (rv.left i.val 56) 56) < rv.signedKey 64 ↔ ¬ (64 ≤ i.val ∧ i.val < 128)) ∧
    (rv.mask i.val 240 = 32 ↔ 32 ≤ i.val ∧ i.val < 48) by decide +kernel) sel.toFin

def number (sel : UInt8) (xs : Bytes) : UInt64 :=
  if 32 ≤ sel.toNat ∧ sel.toNat < 48 then 0 else (VM.unsigned xs).toUInt64

theorem numeric (sel : UInt8) (xs : Bytes) :
    ReleaseWords.numeric sel xs =
      if (sel.toNat < 15 ∨ 64 ≤ sel.toNat ∧ sel.toNat < 128) ∧ xs.length ≠ 8 then none
      else some (number sel xs) := by
  by_cases strict : sel.toNat < 15 ∨ 64 ≤ sel.toNat ∧ sel.toNat < 128
  · by_cases ok : xs.length = 8 <;> simp [ReleaseWords.numeric, strict, ok, guard, number]
  simp [ReleaseWords.numeric, strict, number]

private theorem Code.literal (code : Code (loadLinked text 0) policy side) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+signed side+7) t m)
    (live : Live domain v w t pc m side) (span : Pair.Span domain v m 16 i xs)
    (tag : t (sourceReg side) = sel.toNat) (size : t (lengthReg side) = xs.length) :
    Converted text domain s v w pc policy m side (number sel xs) := by
  let u := masked side t
  have held : Live domain v w u pc m side :=
    ((live.temp (ptrReg side) _ (by cases side <;> rfl)).temp (digitReg side) _ (by cases side <;> rfl)).set _
  have zero : u (reg side) = 0 := by cases side <;> rfl
  have test := code.zero t
  dsimp only at test
  have mask : rv.mask (t (sourceReg side)) 240 = 32 ↔ 32 ≤ sel.toNat ∧ sel.toNat < 48 := by
    rw [tag, (selector sel).2]
  unfold number
  split
  · rename_i zeros
    rw [if_pos (mask.mpr zeros)] at test
    exact held.result zero (hit.then_tail image (by decide) test)
  rename_i other
  rw [if_neg (mt mask.mp other)] at test
  have step := hit.then_tail image (by decide) test
  have edge := code.empty u
  have length : u (lengthReg side) = xs.length := by cases side <;> exact size
  by_cases empty : xs.length = 0
  · rw [if_pos (length.trans empty)] at edge
    rw [List.length_eq_zero_iff.mp empty]
    exact held.result zero (step.then_tail image (by decide) edge)
  rw [if_neg (mt (fun eq => length.symm.trans eq) empty)] at edge
  exact code.read image (step.then_tail image (by decide) edge) held span length empty

private theorem Code.nonregister (code : Code (loadLinked text 0) policy side)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+signed side) t m)
    (live : Live domain v w t pc m side) (span : Pair.Span domain v m 16 i xs)
    (tag : t (sourceReg side) = sel.toNat) :
    if (64 ≤ sel.toNat ∧ sel.toNat < 128) ∧ xs.length ≠ 8 then Answer text domain s v pc m false
    else Converted text domain s v w pc policy m side (number sel xs) := by
  let u := loaded side rv t xs.length
  have held : Live domain v w u pc m side :=
    (((live.temp 12 _ rfl).temp (lengthReg side) _ (by cases side <;> rfl)).temp 12 _ rfl).temp 13 _ rfl
  have sign : rv.signedKey (u 12) < rv.signedKey (u 13) ↔
      ¬ (64 ≤ sel.toNat ∧ sel.toNat < 128) := by
    change rv.signedKey (srai (rv.left (t (sourceReg side)) 56) 56) < rv.signedKey 64 ↔ _
    rw [tag, (selector sel).1]
  have step : Link.AtPC text domain s (fuel+5)
      (if 64 ≤ sel.toNat ∧ sel.toNat < 128 then policy+signed side+5 else policy+signed side+7)
      u m := by
    have := live.stack.top
    have := live.stack.fits 2
    apply hit.then_segment image (by decide)
    rw [code.bank, live.sp, show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => live.stack.mapped k (by omega) (by omega)) span.size ?_
    dsimp only
    by_cases bank : 64 ≤ sel.toNat ∧ sel.toNat < 128
    · rw [if_neg (fun h => sign.mp h bank), if_pos bank]
      exact Link.Reaches.tail _ _ _ _
    rw [if_pos (sign.mpr bank), if_neg bank]
    exact Link.Reaches.tail _ _ _ _
  by_cases bank : 64 ≤ sel.toNat ∧ sel.toNat < 128
  · rw [if_pos bank] at step
    have check := code.check u
    have saved := held.temp 12 8 rfl
    rw [show u (lengthReg side) = xs.length by cases side <;> rfl] at check
    by_cases bad : xs.length ≠ 8
    · rw [if_pos bad] at check
      rw [if_pos ⟨bank, bad⟩]
      exact saved.toFrame.abort layout image (step.then_tail image (by decide) check)
    rw [if_neg bad] at check
    rw [if_neg (fun h => bad h.2)]
    exact code.literal image (step.then_tail image (by decide) check) saved span (by cases side <;> exact tag) (by cases side <;> rfl)
  rw [if_neg bank] at step
  rw [if_neg (fun h => bank h.1)]
  exact code.literal image step held span (by cases side <;> exact tag) (by cases side <;> rfl)

theorem Code.run (code : Code (loadLinked text 0) policy side)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy + if side then 532 else 78) w m)
    (active : Active domain v w pc m) (tag : readLE m 1 (base v+560) = sel.toNat)
    (span : Pair.Span domain v m 16 i xs) :
    match ReleaseWords.numeric sel xs with
    | none => Answer text domain s v pc m false
    | some x => ∃ n t, Frame domain v t pc m ∧ t 8 = v 10 ∧ t 9 = v 13 ∧ t 18 = v 12 ∧
        (if side then t 20 = w 20 else t 19 = v 11) ∧ t (if side then 10 else 20) = x.toNat ∧
        Link.AtPC text domain s n (policy + if side then 825 else 521) t m := by
  have := active.stack.top
  have := active.stack.fits 2
  let t := tagged side w sel.toNat
  have live : Live domain v w t pc m side := ((Live.init side active).temp (sourceReg side) _ (by cases side <;> rfl)).temp (lengthReg side) _ (by cases side <;> rfl)
  change Link.AtPC text domain s fuel (policy+entry side) w m at hit
  have step : Link.AtPC text domain s (fuel+3)
      (if sel.toNat ≥ 15 then policy+signed side else policy+entry side+3) t m := by
    apply hit.then_segment image (by decide)
    rw [code.tag, active.sp, show rv.plus (base v) 560 = base v+560 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) tag ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  rw [numeric]
  by_cases large : sel.toNat ≥ 15
  · rw [if_pos large] at step
    have run := code.nonregister (sel := sel) layout image step live span (by cases side <;> rfl)
    simp only [Nat.not_lt.mpr large, false_or]
    by_cases fail : (64 ≤ sel.toNat ∧ sel.toNat < 128) ∧ xs.length ≠ 8
    · rw [if_pos fail] at run ⊢
      exact run
    rw [if_neg fail] at run ⊢
    exact run
  rw [if_neg large] at step
  let u := sized side t xs.length
  have saved : Live domain v w u pc m side := (live.temp (sourceReg side) _ (by cases side <;> rfl)).temp (lengthReg side) _ (by cases side <;> rfl)
  have check : Link.AtPC text domain s (fuel+3+3)
      (if xs.length ≠ 8 then policy+854 else policy+entry side+6) u m := by
    apply step.then_segment image (by decide)
    rw [code.width, live.sp, show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) span.size ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases bad : xs.length ≠ 8
  · rw [if_pos bad] at check
    rw [if_pos ⟨Or.inl (by omega), bad⟩]
    exact saved.toFrame.abort layout image check
  rw [if_neg bad] at check
  rw [if_neg (fun h => bad h.2)]
  have size : u (lengthReg side) = xs.length := by
    exact (show u (lengthReg side) = 8 by cases side <;> rfl).trans (by omega)
  have result := code.read image (check.then_tail image (by decide) (code.direct u))
    saved span size (by omega)
  have plain : number sel xs = (VM.unsigned xs).toUInt64 := if_neg (by omega)
  rw [plain]
  exact result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Number
