import ExecPolicyLoadCompactCode
import ExecPolicyArithResultMemory
import WalkCharges
import Link.StoreOrder

/-! A failed LOADCOMPACT debit stops before either receipt store.
  A successful one stores the decoded integer in little-endian order at
  sp+16 and transfers to the common eight-byte writer. -/
namespace RegScript.RV64.SailProof.PolicyOp.LoadCompact

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {pc policy compact fuel n left : Nat} {work : Work}

private theorem price : priced rv w n left 13 = fee n := by
  change rv.plus (rv.ltU 0 (rv.right n 32)) 1 = _
  change ((if 0 < n >>> 32 then 1 else 0)+1)%2^64 = _
  rw [Nat.shiftRight_eq_div_pow]
  unfold fee
  split <;> split <;> omega

private theorem Code.check (code : Code text policy compact)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+191) w m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (value : readLE m 8 (base v+560) = n) :
    Link.AtPC text domain s (fuel+6)
      (if work.remaining.toNat < fee n then policy+885 else policy+197)
      (priced rv w n work.remaining.toNat) m := by
  have := active.stack.top
  have := active.stack.fits 2
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.cost, active.sp, active.machine,
    show rv.plus (base v) 560 = base v+560 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega)) value ?_
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.left ?_
  dsimp only
  rw [price]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem Code.pay (code : Code text policy compact)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+197) (priced rv w n work.remaining.toNat) m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (enough : fee n ≤ work.remaining.toNat) :
    Link.AtPC text domain s (fuel+20) (policy+217)
      (paid rv (priced rv w n work.remaining.toNat) work.spent.toNat)
      (Arith.output (base v) (receipt v m (bodyCost work (fee n))) n) := by
  have := active.stack.top
  have := active.stack.fits 2
  have := data.room
  have small : fee n ≤ 32 := by unfold fee; split <;> decide
  apply hit.then_segment image (by decide)
  rw [code.debit]
  dsimp only
  rw [active.sp, active.machine, price,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.spent ?_
  have offset (i : Nat) (small : i ≤ 23) : rv.plus (base v) i = base v + i :=
    Nat.mod_eq_of_lt (by omega)
  rw [offset 16 (by decide), offset 17 (by decide), offset 18 (by decide), offset 19 (by decide),
    offset 20 (by decide), offset 21 (by decide), offset 22 (by decide), offset 23 (by decide)]
  iterate 4 refine Link.Reaches.store rfl ?_
  refine Link.Reaches.store (add_units work.spent small) ?_
  refine Link.Reaches.store (sub_units work.remaining enough) ?_
  -- The two counter stores occur between the two halves of the result.
  have := data.above
  iterate 4 rw [Link.store_order _ 1 _ _ 4 (v 10+16) _ (by omega)]
  iterate 4 rw [Link.store_order _ 1 _ _ 4 (v 10+20) _ (by omega)]
  iterate 4 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

theorem Code.charge (code : Code text policy compact)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+191) w m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (value : readLE m 8 (base v+560) = n) :
    if work.remaining.toNat < fee n then Answer text domain s v pc m false
    else ∃ f t z, Active domain v t pc z ∧ t 12 = base v+16 ∧
      SourceOp.Borrow domain z (base v+16) (ReleaseWords.word n) ∧
      (∀ i, i < base v+16 ∨ base v+24 ≤ i → z i = receipt v m (bodyCost work (fee n)) i) ∧
      Link.AtPC text domain s f (policy+217) t z := by
  have check := code.check image hit active data value
  have held : Active domain v (priced rv w n work.remaining.toNat) pc m := by
    apply active.keep _ (fun _ _ _ => rfl)
    unfold priced
    iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  split
  · rename_i short
    rw [if_pos short] at check
    exact held.toFrame.abort layout image check
  rename_i funded
  rw [if_neg funded] at check
  have step := code.pay image check active data (Nat.le_of_not_lt funded)
  have := data.above
  have := active.stack.top
  have := active.stack.fits 2
  have regs (op : Alu) (t : Registers) (spent : Nat) : Preserved t (paid op t spent) := by
    unfold paid
    iterate 9 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  refine ⟨_, _, _, held.keep (regs rv _ _) ?_, ?_, Arith.output.value (by omega)
    (fun i lo hi => active.stack.mapped i (by omega) (by omega)), fun _ away =>
      Arith.output.keep away, step⟩
  · intro i lo hi
    exact (Arith.output.keep (by omega)).trans (receipt_outside _ _ _ _ (by omega))
  change rv.plus (w 2) 16 = _
  rw [active.sp]
  exact Nat.mod_eq_of_lt (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.LoadCompact
