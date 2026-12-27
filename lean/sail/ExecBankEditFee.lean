import ExecBankFrame
import ExecJoinCharge

/-! Replacement and front insertion both pay for the borrowed
  register in eight-byte units before entering deque_store. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open WalkBatch CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {s back : Cpu} {m a z : RAM} {v w t u : Registers}
  {start fuel pc pool row ptr len n first count arena lengths workspace width reg id age : Nat}
  {b : ReleaseDirectory.Bank} {xs : List UInt8} {work : Work}

def editBalance (op : Alu) (w : Registers) (len left : Nat) :=
  let t := put (put w 11 left) 12 (op.plus len 7)
  put t 12 (op.right (t 12) 3)

structure EditFeeCode (code : List Insn) (start site machine input : Nat) : Prop where
  fee : ∀ op w, runSegment code op 4 site w =
    .read 4 (op.plus (w machine) 20) fun left =>
      let t := editBalance op w (w input) left
      if t 11 < t 12 then .tail (address (start+71)) t else .tail (address (site+4)) t
  pay : ∀ op w, runSegment code op 5 (site+4) w =
    .read 4 (op.plus (w machine) 16) fun spent =>
      let t := BaseOp.Join.debit op w spent
      .write 4 (op.plus (w machine) 16) (op.low (t 12)) <|
      .write 4 (op.plus (w machine) 20) (op.low (t 11)) <|
        .tail (address (site+9)) t

variable {site machine input : Nat}

private theorem feeUnits (left : Nat) (small : len ≤ 520) :
    editBalance rv w len left 12 = VM.units len := by
  change (add len 7 >>> 3) = _
  rw [show add len 7 = len+7 from Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  rfl

private theorem editDebit (op : Alu) (w : Registers) (spent : Nat) :
    let t := BaseOp.Join.debit op w spent
    t 11 = op.subWord (w 11) (w 12) ∧ t 12 = op.plus (op.signed 32 spent) (w 12) ∧
      Preserved w t ∧ t 14 = w 14 := by
  refine ⟨rfl,rfl,?_,rfl⟩
  unfold BaseOp.Join.debit
  iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

theorem EditFeeCode.run (code : EditFeeCode (loadLinked text 0) start site machine input)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel site w m) (frame : Frame domain v w pc m)
    (data : PolicyOp.VerifyMachine domain v m work)
    (arg : w machine = v 10) (valid : machine = 10 ∨ machine = 19)
    (size : w input = len) (small : len ≤ 520) :
    if VM.units len ≤ work.remaining.toNat then
      let a := receipt v m (bodyCost work (VM.units len))
      ∃ u, Frame domain v u pc a ∧ Preserved w u ∧ u 14 = w 14 ∧
        Link.AtPC text domain s (fuel+4+5) (site+9) u a
    else PolicyOp.Answer text domain s v pc m false := by
  have := data.room
  let r := editBalance rv w len work.remaining.toNat
  have cost : r 12 = VM.units len := feeUnits _ small
  have balance : r 11 = work.remaining.toNat := rfl
  have same : Preserved w r := by
    unfold r editBalance
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have source : r machine = v 10 := by rcases valid with rfl | rfl <;> exact arg
  have next : Link.AtPC text domain s (fuel+4)
      (if work.remaining.toNat < VM.units len then start+71 else site+4) r m := by
    apply hit.then_segment image (by decide)
    rw [code.fee, arg, size, show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.left ?_
    change Link.Reaches _ (if r 11 < r 12 then _ else _) _ _
    rw [balance,cost]
    split <;> exact Link.Reaches.tail _ _ _ _
  split
  · rename_i enough
    rw [if_neg (by omega)] at next
    let u := BaseOp.Join.debit rv r work.spent.toNat
    obtain ⟨remaining, spent, held, sizeEq⟩ := editDebit rv r work.spent.toNat
    have preserved := same.trans held
    refine ⟨u, frame.keep preserved (fun i _ hi => receipt_outside _ _ _ _
      (by have := data.above; omega)), preserved, sizeEq, ?_⟩
    apply next.then_segment image (by decide)
    rw [code.pay, source,
      show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.spent ?_
    have debit : rv.low (u 12) = (bodyCost work (VM.units len)).spent.toNat := by
      unfold u
      rw [spent, cost]
      exact PolicyOp.addPrice _ (Nat.lt_of_le_of_lt enough work.remaining.toNat_lt)
    have left : rv.low (u 11) = (bodyCost work (VM.units len)).remaining.toNat := by
      unfold u
      rw [remaining, balance, cost]
      exact sub_units _ enough
    exact Link.Reaches.store debit (Link.Reaches.store left (.tail _ _ _ _))
  rename_i short
  rw [if_pos (by omega)] at next
  exact (frame.keep same (fun _ _ _ => rfl)).abort layout image next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
