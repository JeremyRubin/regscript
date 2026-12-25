import ExecProductEntryRead
import WalkLoopCharge

/-! Both debits use the same two uint32 receipt stores. An
  invalid high destination or a short balance returns failure
  before either store. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc product byte fuel p len : Nat} {kind high : UInt8} {bs : Bytes} {work : Work}

private theorem EntryCode.balance (code : EntryCode (loadLinked text 0) product byte)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (balancePC product kind) w m)
    (active : Active domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work) :
    ∃ n, Link.AtPC text domain s n (if work.remaining.toNat < fee kind then product+199 else product+33)
      (priced rv w (fee kind) work.remaining.toNat) m := by
  have := data.room
  have pos : rv.plus (w 9) 20 = v 10+20 := by
    rw [active.machine]
    exact Nat.mod_eq_of_lt (by omega)
  have mapped : Mapped domain 4 (v 10+20) := fun k lo hi => data.mapped k (by omega) (by omega)
  unfold balancePC at hit
  unfold fee
  by_cases acc : kind = 12
  · rw [if_pos acc] at hit ⊢
    have start : Link.AtPC text domain s (fuel+3)
        (if work.remaining.toNat ≥ 2 then product+33 else product+29)
        (priced rv w 2 work.remaining.toNat) m := by
      apply hit.then_segment image (by decide)
      rw [code.wide, pos]
      refine Link.Reaches.load mapped data.left ?_
      dsimp only
      rw [show priced rv w 2 work.remaining.toNat 10 = 2 from rfl]
      split <;> exact Link.Reaches.tail _ _ _ _
    by_cases enough : work.remaining.toNat ≥ 2
    · rw [if_pos enough] at start
      rw [if_neg (by omega)]
      exact ⟨_, start⟩
    rw [if_neg enough] at start
    rw [if_pos (by omega)]
    exact ⟨_, start.then_tail image (by decide) (code.reject _)⟩
  rw [if_neg acc] at hit ⊢
  refine ⟨fuel+3, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.narrow, pos]
  refine Link.Reaches.load mapped data.left ?_
  dsimp only
  rw [show priced rv w 1 work.remaining.toNat 10 = 1 from rfl]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem EntryCode.pay (code : EntryCode (loadLinked text 0) product byte)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (product+33) w m)
    (active : Active domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work)
    (cost : w 10 = fee kind) (balance : w 11 = work.remaining.toNat)
    (enough : fee kind ≤ work.remaining.toNat) :
    let a := receipt v m (bodyCost work (fee kind))
    ∃ t, Active domain v t pc a ∧ Link.AtPC text domain s (fuel+5) (product+38) t a := by
  have := data.room
  have := data.above
  refine ⟨debited rv w work.spent.toNat, ?_, ?_⟩
  · apply active.keep _ (fun k lo hi => receipt_outside _ _ _ _ (by omega))
    unfold debited
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  apply hit.then_segment image (by decide)
  rw [code.debit, active.machine,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.spent ?_
  have fields (op : Alu) :
      debited op w work.spent.toNat 10 = op.plus (op.signed 32 work.spent.toNat) (w 10) ∧
      debited op w work.spent.toNat 11 = op.subWord (w 11) (w 10) := ⟨rfl, rfl⟩
  dsimp only
  rw [(fields rv).1, (fields rv).2, cost, balance]
  have small : fee kind ≤ 32 := by unfold fee; split <;> decide
  exact Link.Reaches.store (add_units work.spent small)
    (.store (sub_units work.remaining enough) (Link.Reaches.tail _ _ _ _))

theorem EntryCode.run (code : EntryCode (loadLinked text 0) product byte)
    (leaf : Link.Leaf text byte rsByteBytes) (hit : Link.AtPC text domain s fuel product v m)
    (stack : Stack domain v pc) (op : v 12 = kind.toNat)
    (data : PolicyOp.VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (if kind = 12 then high::bs else bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (clear : p+len ≤ v 10+16 ∨ v 10+24 ≤ p) :
    ∃ a, Scratch v a m ∧
      if 16 ≤ destination kind high ∨ work.remaining.toNat < fee kind then
        PolicyOp.Answer text domain s v pc a false
      else
        let paid := receipt v a (bodyCost work (fee kind))
        ∃ n w, Active domain v w pc paid ∧ OperandReader (v 11) p len paid bs ∧
          readLE paid 1 (base v+15) = destination kind high ∧
          Link.AtPC text domain s n (product+38) w paid := by
  obtain ⟨a, same, out⟩ :=
    code.readDestination leaf hit stack op header above wire input apart
  refine ⟨a, same, ?_⟩
  by_cases bad : 16 ≤ destination kind high
  · rw [if_pos bad] at out
    rw [if_pos (Or.inl bad)]
    exact out
  rw [if_neg bad] at out
  obtain ⟨_, w, live, tail, tag, branch⟩ := out
  have view := data.keep (a := a) (fun i lo _ => same i (by omega) (by omega))
  obtain ⟨_, start⟩ := code.balance leaf.toImage branch live view
  let t := priced rv w (fee kind) work.remaining.toNat
  have held : Active domain v t pc a := by
    apply live.keep _ (fun _ _ _ => rfl)
    unfold t priced
    exact Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)
  by_cases short : work.remaining.toNat < fee kind
  · rw [if_pos short] at start
    rw [if_pos (Or.inr short)]
    exact held.toFrame.abort code.toLayout leaf.toImage start
  rw [if_neg short] at start
  rw [if_neg (not_or.mpr ⟨bad, short⟩)]
  have cost : t 10 = fee kind := by unfold t fee; split <;> rfl
  obtain ⟨u, active, next⟩ := code.pay leaf.toImage start held view cost rfl (Nat.le_of_not_gt short)
  have := stack.top
  exact ⟨_, u, active, tail.keep (fun i scope => receipt_outside _ _ _ _ (by omega)),
    (read_same _ _ (fun k lo hi => receipt_outside _ _ _ _ (by omega))).trans tag, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
