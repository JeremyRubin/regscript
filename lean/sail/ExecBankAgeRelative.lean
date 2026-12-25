import ExecBankAgeOrdinalCode

/-! Lookup and relative arithmetic after the active ordinal has been checked. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start word pc fuel p len id op pool value : Nat}
  {tag upper : UInt8} {bs rest : Bytes}
variable {i delta : Nat} {ord : Option Nat}

def relative (n : Nat) (ordinal : Option Nat) : Option Nat := do
  let current ← ordinal
  if n < 128 then return n-64+current
  if n < 192 then
    guard (current ≤ n-128)
    return n-128-current
  guard (208 ≤ n ∧ n < 240)
  return n-208+2*current

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start id op pool : Nat) (m : RAM) : Option Nat → Prop
  | none => PolicyOp.Answer text domain s v pc m false
  | some x => Ready text domain s v pc start id op pool x m

theorem offset {n : Nat} (small : n < 256) (atLeast : delta ≤ n) :
    rv.plus n (2^64-delta) = n-delta := by
  change (n+(2^64-delta))%2^64 = _
  rw [show n + (2^64-delta) = (n-delta)+2^64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private theorem registerFields (alu : Alu) (w : Registers) :
    let t := put (put w 14 (alu.plus (w 12) (2^64-192))) 11 (alu.plus 0 14)
    t 11 = alu.plus 0 14 ∧ t 14 = alu.plus (w 12) (2^64-192) := ⟨rfl, rfl⟩

theorem OrdinalCode.classify
    (code : OrdinalCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+361) w m)
    (active : Active domain v w pc m id op pool) (operand : w 12 = tag.toNat) :
    ∃ t, Live domain v t pc m id op pool ∧ t 12 = tag.toNat ∧
      (192 ≤ tag.toNat ∧ tag.toNat < 207 → t 14 = tag.toNat-192) ∧
      Link.AtPC text domain s (fuel+3)
        (start+(if 192 ≤ tag.toNat ∧ tag.toNat < 207 then 364 else 428)) t m := by
  let t := put (put w 14 (rv.plus (w 12) (2^64-192))) 11 (rv.plus 0 14)
  obtain ⟨limit, index⟩ := registerFields rv w
  have eq : t 11 < t 14 ↔ ¬ (192 ≤ tag.toNat ∧ tag.toNat < 207) := by
    unfold t
    rw [limit, index, operand]
    exact (show ∀ j : Fin 256, 14 < rv.plus j.val (2^64-192) ↔
      ¬ (192 ≤ j.val ∧ j.val < 207) by decide +kernel) tag.toFin
  refine ⟨t, ((Live.ofActive active).put 14 _ (by decide)).put 11 _ (by decide), operand, ?_, ?_⟩
  · intro range
    unfold t
    rw [index, operand, offset tag.toNat_lt range.1]
  apply hit.then_tail image (by decide)
  rw [code.test]
  dsimp only
  by_cases ok : 192 ≤ tag.toNat ∧ tag.toNat < 207
  · rw [if_pos ok]
    erw [if_neg (mt eq.mp (fun ne => ne ok))]
  rw [if_neg ok]
  erw [if_pos (eq.mpr ok)]

structure Position (domain : Nat → Prop) (v : Registers) (m : RAM) (i : Nat) : Prop where
  fits : v 10+74 ≤ 2^64
  mapped : Mapped domain 1 (v 10+72)
  read : readLE m 1 (v 10+72) = i

theorem Position.small (data : Position domain v m i) : i < 256 :=
  data.read ▸ read_fits m 1 _

private theorem plusValue (alu : Alu) (w : Registers) (i delta : Nat) :
    relativeArgs alu w i delta 12 = alu.left (alu.plus (w 12) (2^64-delta)) 32 := rfl

private theorem twiceValue (alu : Alu) (w : Registers) (i delta : Nat) :
    put (relativeArgs alu w i delta) 11 (alu.left i 1) 12 =
      alu.left (alu.plus (w 12) (2^64-delta)) 32 := rfl

theorem OrdinalCode.plus
    (code : OrdinalCode (loadLinked text 0) start)
    (write : StoreCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+432) w m)
    (data : Live domain v w pc m id op pool) (operand : w 12 = tag.toNat)
    (mode : 64 ≤ tag.toNat) (row : Position domain v m i) :
    Ready text domain s v pc start id op pool (tag.toNat-64+ i) m := by
  have := row.fits
  have := row.small
  have := tag.toNat_lt
  have step : Link.AtPC text domain s (fuel+4) (start+193) (relativeArgs rv w i 64) m := by
    apply hit.then_segment image (by decide)
    rw [code.forward, data.machine,
      show rv.plus (v 10) 72 = v 10+72 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load row.mapped row.read (Link.Reaches.tail _ _ _ _)
  refine write.sum image step ?_ ?_ rfl (by omega) (by omega)
  · unfold relativeArgs
    iterate 3 refine Live.put ?_ _ _ (by decide)
    exact data
  rw [plusValue, operand, offset tag.toNat_lt mode]

theorem OrdinalCode.twice
    (code : OrdinalCode (loadLinked text 0) start)
    (write : StoreCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+513) w m)
    (data : Live domain v w pc m id op pool) (operand : w 12 = tag.toNat)
    (mode : 208 ≤ tag.toNat) (row : Position domain v m i) :
    Ready text domain s v pc start id op pool (tag.toNat-208+2* i) m := by
  have := row.fits
  have := row.small
  have := tag.toNat_lt
  have step : Link.AtPC text domain s (fuel+5) (start+193)
      (put (relativeArgs rv w i 208) 11 (rv.left i 1)) m := by
    apply hit.then_segment image (by decide)
    rw [code.doubled, data.machine,
      show rv.plus (v 10) 72 = v 10+72 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load row.mapped row.read (Link.Reaches.tail _ _ _ _)
  refine write.sum image step ?_ ?_ ?_ (by omega) (by omega)
  · unfold relativeArgs
    iterate 4 refine Live.put ?_ _ _ (by decide)
    exact data
  · rw [twiceValue, operand, offset tag.toNat_lt mode]
  change ((i <<< 1)%2^64) = _
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
