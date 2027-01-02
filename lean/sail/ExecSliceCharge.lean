import ExecSliceCanonical
import WalkCharges

/-! A packed slice reserves one work unit per started eight bytes
  of output. No receipt word changes on an early return. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge ReleaseSliceFields

namespace ChargeCode

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc slice fuel pos : Nat} {f : Fields} {work : Work} {ord : Option Nat}

private theorem pay (code : ChargeCode (loadLinked text 0) slice)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+194) w m)
    (active : Active domain v w pc m) (fields : Positioned w f pos)
    (machine : PolicyOp.VerifyMachine domain v m work)
    (width : w 18 = f.width) (bound : f.width < 1024)
    (balance : w 10 = work.remaining.toNat) (amount : w 12 = VM.units f.width)
    (enough : VM.units f.width ≤ work.remaining.toNat) :
    let paid := receipt v m (bodyCost work (VM.units f.width))
    ∃ n u, Charged domain v u pc paid f pos ∧ Link.AtPC text domain s n (slice+199) u paid := by
  have := machine.room
  have := machine.above
  refine ⟨fuel+5, debited rv w work.spent.toNat, ⟨?_, ⟨fields.width, fields.length, fields.start,
    fields.selector, fields.bytes, fields.program⟩, width⟩, ?_⟩
  · apply active.keep _ (fun k lo hi => receipt_outside _ _ _ _ (by omega))
    unfold debited
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  apply hit.then_segment image (by decide)
  rw [code.debit, active.machine,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => machine.mapped k (by omega) (by omega)) machine.spent ?_
  have values (op : Alu) :
      debited op w work.spent.toNat 12 = op.plus (op.signed 32 work.spent.toNat) (w 12) ∧
      debited op w work.spent.toNat 10 = op.subWord (w 10) (w 12) := ⟨rfl, rfl⟩
  dsimp only
  rw [(values rv).1, (values rv).2, balance, amount]
  have small : VM.units f.width ≤ 319 := by unfold VM.units; omega
  exact Link.Reaches.store (PolicyOp.addPrice work.spent (by omega))
    (.store (sub_units work.remaining enough) (Link.Reaches.tail _ _ _ _))

private theorem finish (code : ChargeCode (loadLinked text 0) slice)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+189) w m)
    (active : Active domain v w pc m) (fields : Positioned w f pos)
    (machine : PolicyOp.VerifyMachine domain v m work) (bound : f.width < 1024) :
    if work.remaining.toNat < VM.units f.width then PolicyOp.Answer text domain s v pc m false
    else
      let paid := receipt v m (bodyCost work (VM.units f.width))
      ∃ n u, Charged domain v u pc paid f pos ∧ Link.AtPC text domain s n (slice+199) u paid := by
  have := machine.room
  let r := priced rv w work.remaining.toNat
  have held : Active domain v r pc m :=
    (((active.put 10 _ (by decide)).put 18 _ (by decide)).put 12 _ (by decide)).put 12 _ (by decide)
  have width : rv.addWord (w 24) 0 = f.width := by
    rw [fields.width]
    simp only [rv, addw, sx]
    split <;> omega
  have amount : priced rv w work.remaining.toNat 12 = VM.units f.width := by
    have value (op : Alu) : priced op w work.remaining.toNat 12 =
        op.right (op.plus (op.addWord (w 24) 0) 7) 3 := rfl
    rw [value, width, show rv.plus f.width 7 = f.width+7 from Nat.mod_eq_of_lt (by omega)]
    exact Nat.shiftRight_eq_div_pow _ _
  have branch : Link.AtPC text domain s (fuel+5)
      (if work.remaining.toNat < VM.units f.width then slice+222 else slice+194) r m := by
    apply hit.then_segment image (by decide)
    rw [code.balance, active.machine,
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => machine.mapped k (by omega) (by omega)) machine.left ?_
    dsimp only
    rw [amount]
    split <;> exact Link.Reaches.tail _ _ _ _
  split
  · rename_i short
    rw [if_pos short] at branch
    exact held.toFrame.abort layout image branch
  rename_i enough
  rw [if_neg enough] at branch
  exact code.pay image branch held ⟨fields.width, fields.length, fields.start,
    fields.selector, fields.bytes, fields.program⟩ machine width bound rfl amount
    (Nat.le_of_not_gt enough)

theorem run {form : Form} {a : UInt8} (code : ChargeCode (loadLinked text 0) slice)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+142) w m)
    (active : Tracked domain v w pc m) (decoded : Decoded w f)
    (kind : v 12 = formCode form) (tag : Tag domain v m a)
    (machine : PolicyOp.VerifyMachine domain v m work)
    (ordinal : (if readLE m 1 (v 10+65) = 0 then none else some (readLE m 1 (v 10+64))) = ord)
    (startBound : f.start < 2^22) (lengthBound : f.length < 1024) (widthBound : f.width < 1024) :
    if invalid form a f then PolicyOp.Answer text domain s v pc m false else
    match f.offset ord with
    | none => PolicyOp.Answer text domain s v pc m false
    | some pos =>
      if f.width = 0 ∨ 520 < f.width ∨ work.remaining.toNat < VM.units f.width then
        PolicyOp.Answer text domain s v pc m false
      else
        let paid := receipt v m (bodyCost work (VM.units f.width))
        ∃ n u, Charged domain v u pc paid f pos ∧ Link.AtPC text domain s n (slice+199) u paid := by
  have valid := code.check layout image hit active decoded widthBound
  by_cases bad : f.width = 0 ∨ 520 < f.width
  · rw [if_pos bad] at valid
    split
    · exact valid
    cases f.offset ord
    · exact valid
    dsimp only
    rw [if_pos (by omega)]
    exact valid
  rw [if_neg bad] at valid
  obtain ⟨_, held, fields, index, next⟩ := valid
  have tested := code.canonical layout image next held kind fields index tag startBound lengthBound
  unfold Checked at tested
  split
  · rename_i alias
    rw [if_pos alias] at tested
    exact tested
  rename_i ok
  rw [if_neg ok] at tested
  obtain ⟨_, _, args, resume⟩ := tested
  have out := code.position layout image resume args.toActive args.toPositioned args.index
    machine ordinal startBound lengthBound
  cases h : f.offset ord <;> rw [h] at out
  · exact out
  obtain ⟨_, _, live, ready, step⟩ := out
  have ne : f.width ≠ 0 := by omega
  have le : ¬ 520 < f.width := by omega
  simp only [ne, le, false_or]
  exact code.finish layout image step live ready machine widthBound

end ChargeCode

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
