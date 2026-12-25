import ExecBankAgeRelative

/-! Execute all three ordinal-relative age forms and reject out-of-range values. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start word pc fuel p len id op pool value : Nat}
  {tag upper : UInt8} {bs rest : Bytes}
variable {i : Nat} {ord : Option Nat}

private theorem minusFields (alu : Alu) (w : Registers) (i : Nat) :
    differenceArgs alu w i 12 = alu.plus (w 12) (2^64-128) ∧
    differenceArgs alu w i 11 = i := ⟨rfl, rfl⟩

theorem OrdinalCode.minus
    (code : OrdinalCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start)
    (write : StoreCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+452) w m)
    (data : Live domain v w pc m id op pool) (operand : w 12 = tag.toNat)
    (range : 128 ≤ tag.toNat ∧ tag.toNat < 192) (row : Position domain v m i) :
    Result text domain s v pc start id op pool m (relative tag.toNat (some i)) := by
  have := row.fits
  have := row.small
  let t := differenceArgs rv w i
  obtain ⟨low, high⟩ := minusFields rv w i
  have next : Link.AtPC text domain s (fuel+3) (start+(if tag.toNat-128 < i then 52 else 455)) t m := by
    apply hit.then_segment image (by decide)
    rw [code.enough, data.machine,
      show rv.plus (v 10) 72 = v 10+72 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load row.mapped row.read ?_
    dsimp only
    rw [low, high, operand, offset tag.toNat_lt range.1]
    split <;> exact Link.Reaches.tail _ _ _ _
  have saved : Live domain v t pc m id op pool :=
    (data.put 11 _ (by decide)).put 12 _ (by decide)
  simp only [relative, Option.bind, bind, pure, guard,
    if_neg (Nat.not_lt.mpr range.1), if_pos range.2]
  by_cases small : i ≤ tag.toNat-128
  · rw [if_neg (Nat.not_lt.mpr small)] at next
    rw [if_pos small]
    have subtract := next.then_tail image (by decide) (code.difference rv t)
    have diff : rv.minus (t 12) (t 11) = tag.toNat-128- i := by
      unfold t
      rw [low, high, operand, offset tag.toNat_lt range.1]
      change ((tag.toNat-128)+2^64- i)%2^64 = _
      rw [show (tag.toNat-128)+2^64- i = (tag.toNat-128- i)+2^64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    exact store write.subtract write.reverse (.inr write.back) image subtract
      (saved.put 12 _ (by decide)) ((if_pos rfl).trans diff) (by omega)
  rw [if_pos (Nat.lt_of_not_ge small)] at next
  rw [if_neg small]
  exact saved.toFrame.abort layout image next

private theorem doubleFields (alu : Alu) (w : Registers) :
    let t := put (put w 11 (alu.plus (w 12) (2^64-208))) 14 (alu.plus 0 31)
    t 14 = alu.plus 0 31 ∧ t 11 = alu.plus (w 12) (2^64-208) := ⟨rfl, rfl⟩

theorem OrdinalCode.doubleCase
    (code : OrdinalCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start)
    (write : StoreCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+510) w m)
    (data : Live domain v w pc m id op pool) (operand : w 12 = tag.toNat)
    (range : 192 ≤ tag.toNat) (row : Position domain v m i) :
    Result text domain s v pc start id op pool m (relative tag.toNat (some i)) := by
  let t := put (put w 11 (rv.plus (w 12) (2^64-208))) 14 (rv.plus 0 31)
  have eq : t 14 < t 11 ↔ ¬ (208 ≤ tag.toNat ∧ tag.toNat < 240) := by
    obtain ⟨limit, index⟩ := doubleFields rv w
    unfold t
    rw [limit, index, operand]
    exact (show ∀ j : Fin 256, 31 < rv.plus j.val (2^64-208) ↔
      ¬ (208 ≤ j.val ∧ j.val < 240) by decide +kernel) tag.toFin
  have saved : Live domain v t pc m id op pool :=
    (data.put 11 _ (by decide)).put 14 _ (by decide)
  have test := code.checkDouble rv w
  dsimp only at test
  simp only [relative, bind, Option.bind, pure, guard,
    if_neg (show ¬ tag.toNat < 128 by omega), if_neg (Nat.not_lt.mpr range)]
  by_cases ok : 208 ≤ tag.toNat ∧ tag.toNat < 240
  · erw [if_neg (mt eq.mp (fun ne => ne ok))] at test
    rw [if_pos ok]
    exact code.twice (tag := tag) write image (hit.then_tail image (by decide) test)
      saved operand ok.1 row
  erw [if_pos (eq.mpr ok)] at test
  rw [if_neg ok]
  exact saved.toFrame.abort layout image (hit.then_tail image (by decide) test)

theorem OrdinalCode.present
    (code : OrdinalCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start)
    (write : StoreCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+430) w m)
    (data : Live domain v w pc m id op pool) (operand : w 12 = tag.toNat)
    (range : 64 ≤ tag.toNat) (row : Position domain v m i) :
    Result text domain s v pc start id op pool m (relative tag.toNat (some i)) := by
  let t := put w 11 (rv.left (w 12) 56)
  have eq : rv.signedKey (t 11) < rv.signedKey 0 ↔ ¬ tag.toNat < 128 := by
    change rv.signedKey (rv.left (w 12) 56) < rv.signedKey 0 ↔ _
    rw [operand]
    exact (show ∀ j : Fin 256, rv.signedKey (rv.left j.val 56) < rv.signedKey 0 ↔
      ¬ j.val < 128 by decide +kernel) tag.toFin
  have saved : Live domain v t pc m id op pool := data.put 11 _ (by decide)
  have test := code.sign rv w
  dsimp only at test
  by_cases low : tag.toNat < 128
  · erw [if_neg (mt eq.mp (fun ne => ne low))] at test
    simp only [relative, bind, Option.bind, pure, if_pos low]
    exact code.plus (tag := tag) write image (hit.then_tail image (by decide) test)
      saved operand range row
  erw [if_pos (eq.mpr low)] at test
  have next := hit.then_tail image (by decide) test
  let u := put t 11 (rv.plus 0 191)
  have kept : Live domain v u pc m id op pool := saved.put 11 _ (by decide)
  have rev := code.reversed rv t
  dsimp only at rev
  rw [show put t 11 (rv.plus 0 191) 12 = tag.toNat from operand,
    show put t 11 (rv.plus 0 191) 11 = 191 from rfl] at rev
  by_cases high : 191 < tag.toNat
  · rw [if_pos high] at rev
    exact code.doubleCase layout write image (next.then_tail image (by decide) rev)
      kept operand (by omega) row
  rw [if_neg high] at rev
  exact code.minus layout write image (next.then_tail image (by decide) rev)
    kept operand (by omega) row

theorem OrdinalCode.run
    (code : OrdinalCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start)
    (write : StoreCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+428) w m)
    (data : Live domain v w pc m id op pool) (operand : w 12 = tag.toNat)
    (range : 64 ≤ tag.toNat) (room : v 10+74 ≤ 2^64)
    (mapped : Mapped domain 74 (v 10))
    (bound : (if readLE m 1 (v 10+73) = 0 then none else some (readLE m 1 (v 10+72))) = ord) :
    Result text domain s v pc start id op pool m (relative tag.toNat ord) := by
  let enabled := readLE m 1 (v 10+73)
  have next : Link.AtPC text domain s (fuel+2) (start+(if enabled = 0 then 52 else 430))
      (put w 11 enabled) m := by
    apply hit.then_segment image (by decide)
    rw [code.live, data.machine, show rv.plus (v 10) 73 = v 10+73 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun j lo hi => mapped j (by omega) hi) (show readLE m 1 (v 10+73) = enabled from rfl) ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  have saved := data.put 11 enabled (by decide)
  rw [← bound]
  by_cases empty : enabled = 0
  · rw [if_pos empty] at next ⊢
    exact saved.toFrame.abort layout image next
  rw [if_neg empty] at next ⊢
  exact code.present layout write image next saved operand range
    ⟨room, fun j lo hi => mapped j (by omega) (by omega), rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
