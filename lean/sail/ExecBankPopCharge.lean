import ExecBankPopEdit
import ExecBankWrite
import ExecPolicyVerifyCharge

/-! The pop price is charged once after updating the row and before the
  register write. A rejected debit returns with that row already edited. -/
namespace RegScript.RV64.SailProof.BankOp.Pop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel p n writer : Nat} {work : Work} {xs : Bytes}

private theorem Code.cost (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+216) w m)
    (ready : Ready domain v w pc m p xs.length) (data : PolicyOp.VerifyMachine domain v m work)
    (amount : units rv xs.length = VM.units xs.length) :
    ∃ t, Ready domain v t pc m p xs.length ∧ t 12 = work.remaining.toNat ∧
      t 11 = VM.units xs.length ∧ Link.AtPC text domain s (fuel+4)
        (if work.remaining.toNat < VM.units xs.length then start+52 else start+220) t m := by
  have := data.room
  have value (alu : Alu) (left : Nat) :
      tested alu w left 11 = units alu (w 14) ∧ tested alu w left 12 = left := ⟨rfl,rfl⟩
  have frame (alu : Alu) (left : Nat) : Ready domain v (tested alu w left) pc m p xs.length := by
    refine ⟨?_,ready.machine,ready.dst,ready.len,ready.pointer⟩
    unfold tested
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact ready.toFrame
  obtain ⟨cost, balance⟩ := value rv work.remaining.toNat
  rw [ready.len, amount] at cost
  refine ⟨_, frame rv _, balance, cost, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.balance, ready.machine,
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.left ?_
  dsimp only
  rw [cost, balance]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem Code.debit (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+220) w m)
    (ready : Ready domain v w pc m p n) (data : PolicyOp.VerifyMachine domain v m work)
    (left : w 12 = work.remaining.toNat) (cost : w 11 = VM.units n)
    (enough : VM.units n ≤ work.remaining.toNat) :
    Link.AtPC text domain s (fuel+8) (start+228) (paid rv w work.spent.toNat p)
      (receipt v m (bodyCost work (VM.units n))) := by
  have := data.room
  have := ready.stack.top
  have := ready.stack.fits 2
  apply hit.then_segment image (by decide)
  rw [code.pay, ready.machine, ready.sp,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega),
    left, cost]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.spent ?_
  refine Link.Reaches.load (fun i lo hi => ready.stack.mapped i (by omega) (by omega)) ready.pointer ?_
  exact Link.Reaches.store (PolicyOp.addPrice work.spent (Nat.lt_of_le_of_lt enough work.remaining.toNat_lt))
    (Link.Reaches.store (sub_units work.remaining enough) (Link.Reaches.tail _ _ _ _))

theorem Code.charge (code : Code (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (write : WriteCode (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+216) w m)
    (ready : Ready domain v w pc m p xs.length) (data : PolicyOp.VerifyMachine domain v m work)
    (value : SourceOp.Borrow domain m p xs) (clear : SourceOp.MeterClear (v 10) p xs.length) :
    if VM.units xs.length ≤ work.remaining.toNat then
      ∃ u, Write text domain s v u pc writer start (receipt v m (bodyCost work (VM.units xs.length))) p xs
    else PolicyOp.Answer text domain s v pc m false := by
  obtain ⟨t, live, left, amount, next⟩ :=
    code.cost (xs := xs) image hit ready data (PolicyOp.price value data.room clear)
  split
  · rename_i enough
    rw [if_neg (Nat.not_lt_of_ge enough)] at next
    have call := code.debit image next live data left amount enough
    have := value.room
    have := data.above
    have fields (alu : Alu) : paid alu t work.spent.toNat p 11 = alu.plus (t 13) 0 ∧
        paid alu t work.spent.toNat p 13 = alu.plus (t 14) 0 := ⟨rfl,rfl⟩
    have saved (alu : Alu) : Frame domain v (paid alu t work.spent.toNat p) pc m := by
      unfold paid
      iterate 6 refine Frame.put ?_ _ _ (by decide)
      exact live.toFrame
    let z := receipt v m (bodyCost work (VM.units xs.length))
    have same (i : Nat) (away : i < v 10+16 ∨ v 10+24 ≤ i) : z i = m i := by
      unfold z receipt
      rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
    have frame := (saved rv).keep (a := z) (.refl _) (fun i _ hi => same i (by omega))
    obtain ⟨dst, len⟩ := fields rv
    rw [live.dst] at dst
    rw [live.len] at len
    exact write.prepare image call frame live.machine
      (dst.trans (Nat.mod_eq_of_lt (live.stack.fits 13))) rfl
      (len.trans (Nat.mod_eq_of_lt (by omega)))
      (value.keep (fun i lo hi => same i (by unfold SourceOp.MeterClear at clear; omega)))
  rename_i short
  rw [if_pos (Nat.lt_of_not_ge short)] at next
  exact live.toFrame.abort layout image next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Pop
