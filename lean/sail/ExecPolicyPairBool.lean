import ExecPolicyPairBoolPrice
import ExecPolicyPairPaid

/-! A failed Boolean pair charge takes the same epilogue as a missing
  operand. A funded charge preserves both live spans for the chosen
  short-circuit byte scan. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel i j : Nat}
  {xs ys : Bytes} {work : Work}

structure BoolReady (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (work : Work) (i j : Nat) (xs ys : Bytes) : Prop extends Active domain v w pc m where
  data : VerifyMachine domain v m work
  first : Span domain v m 16 i xs
  second : Span domain v m 560 j ys
  rightSize : w 10 = ys.length
  pool : w 11 = readLE m 8 (v 10+352)
  leftSize : w 13 = xs.length
  ptr : w 14 = i
  tag : w 15 = 8

private theorem boolPriced.keep (op : Alu) (x y left : Nat) :
    Preserved w (boolPriced op w x y left) := by
  unfold boolPriced
  iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem boolPaid.ready (active : Active domain v w pc m)
    (data : VerifyMachine domain v m work) (first : Span domain v m 16 i xs)
    (second : Span domain v m 560 j ys) (right : w 10 = ys.length) (left : w 13 = xs.length)
    (next : Work) : BoolReady domain v (boolPaid rv w work.spent.toNat (readLE m 8 (v 10+352)) i)
      pc (receipt v m next) next i j xs ys := by
  have top := active.stack.top
  have := data.above
  have kept (op : Alu) (spent pool : Nat) : Preserved w (boolPaid op w spent pool i) := by
    unfold boolPaid
    iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  refine ⟨active.keep (kept _ _ _) (fun k lo hi => receipt_outside _ _ _ _ (by omega)),
    machinePaid data next, first.paid top data.above (by decide) next,
    second.paid top data.above (by decide) next, right, ?_, left, rfl, rfl⟩
  exact (read_same 8 (v 10+352) (fun k lo hi => receipt_outside v m next k (by omega))).symm

theorem BoolCode.charge (code : BoolCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+187) w m) (active : Active domain v w pc m)
    (data : VerifyMachine domain v m work) (first : Span domain v m 16 i xs)
    (second : Span domain v m 560 j ys) (limit : xs.length+ys.length ≤ 2*520) :
    if work.remaining.toNat < VM.units (xs.length+ys.length) then Answer text domain s v pc m false
    else
      let paid := bodyCost work (VM.units (xs.length+ys.length))
      ∃ t, BoolReady domain v t pc (receipt v m paid) paid i j xs ys ∧
        Link.AtPC text domain s (fuel+16) (if v 12 = 8 then policy+203 else policy+875) t
          (receipt v m paid) := by
  have checked := code.balance image hit active data first.size second.size limit
  let t := boolPriced rv w xs.length ys.length work.remaining.toNat
  have held : Active domain v t pc m :=
    active.keep (boolPriced.keep _ _ _ _) (fun _ _ _ => rfl)
  split
  · rename_i short
    rw [if_pos short] at checked
    exact held.toFrame.abort layout image checked
  rename_i funded
  rw [if_neg funded] at checked
  have amount : t 12 = VM.units (xs.length+ys.length) := boolPriced.price limit
  have enough := Nat.le_of_not_lt funded
  have debit := code.pay (x := xs.length) (y := ys.length) image checked held data
    first.pointer rfl amount limit enough
  exact ⟨_, boolPaid.ready held data first second rfl rfl _, debit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
