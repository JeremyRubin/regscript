import ExecBankPushCode

/-! Read the register and charge before entering deque_push. A short
  balance takes the failure epilogue without touching the bank. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {m a : RAM} {s back : Cpu}
  {v w t u : Registers} {start pc fuel pool id op workspace width reg len p push : Nat}
  {work : Work} {ok : Bool}

theorem PushCode.operand (code : PushCode (loadLinked text 0) start push)
    (read : ResidentCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+131) w m)
    (live : Active domain v w pc m id op pool)
    (src : EditSource domain v m pool workspace width reg len) :
    let a := span v m (selected m pool workspace width reg) len
    ∃ f t, Frame domain v t pc a ∧ t 10 = v 10 ∧ t 8 = pool ∧ t 11 = id ∧ t 19 = op ∧
      t 15 = len ∧ Link.AtPC text domain s f (start+217) t a := by
  let mask := readLE m 2 (pool+1874)
  let r := flagRegs rv w 12 13 mask
  have frame : Frame domain v r pc m := by
    unfold r flagRegs
    iterate 3 apply Frame.put _ _ _ (by decide)
    exact live.toFrame
  have bit : r 12 = (dirty m pool reg).toNat := by
    change rv.mask (rv.shift mask (w 13)) 1 = _
    rw [live.dst,src.dst]; exact src.mask
  have := src.room
  have next : Link.AtPC text domain s (fuel+4)
      (if dirty m pool reg then start+135 else start+188) r m := by
    apply hit.then_segment image (by decide)
    rw [code.clean, live.deques, show rv.plus pool 1874 = pool+1874 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load src.flags (show readLE m 2 (pool+1874) = mask from rfl) ?_
    change Link.Reaches _ (if r 12 = 0 then _ else _) _ _
    rw [bit]
    cases dirty m pool reg <;> exact Link.Reaches.tail _ _ _ _
  obtain ⟨f, t, kept, mach, deques, _, kind, bank, size, endAt⟩ :=
    read.read image false next frame live.machine (live.dst.trans src.dst) live.deques src
  exact ⟨f, t, kept, mach, deques.trans live.deques, (bank rfl).trans live.bank, kind.trans live.index,
    size, endAt⟩

private theorem balanceFields (left : Nat) (size : w 15 = len) (small : len ≤ 520) :
    let r := pushBalance rv w left
    r 12 = VM.units len ∧ r 13 = left ∧ Preserved w r ∧ r 10 = w 10 ∧ r 15 = len := by
  refine ⟨?_, rfl, ?_, rfl, size⟩
  · change (add (w 15) 7 >>> 3) = _
    rw [size, show add len 7 = len+7 from Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    rfl
  unfold pushBalance
  iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem receiptFields (alu : Alu) (w : Registers) (spent p : Nat) :
    let t := pushReceipt alu w spent p
    t 14 = alu.plus (alu.signed 32 spent) (w 12) ∧ t 13 = alu.subWord (w 13) (w 12) ∧
      t 10 = w 10 ∧ t 19 = alu.plus (w 19) (2^64-1) ∧ t 12 = p ∧ t 15 = w 15 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PushCode.pay (code : PushCode (loadLinked text 0) start push)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+217) w m)
    (frame : Frame domain v w pc m) (machine : w 10 = v 10) (deques : w 8 = pool)
    (bank : w 11 = id) (kind : w 19 = op) (size : w 15 = len) (small : len ≤ 520)
    (data : PolicyOp.VerifyMachine domain v m work)
    (ptr : readLE m 8 (base v+8) = p) :
    if VM.units len ≤ work.remaining.toNat then
      let a := receipt v m (bodyCost work (VM.units len))
      ∃ t, Frame domain v t pc a ∧ t 8 = pool ∧ t 11 = id ∧ t 12 = p ∧ t 15 = len ∧
        t 19 = rv.plus op (2^64-1) ∧
        Link.AtPC text domain s (fuel+4+7) (start+228) t a
    else PolicyOp.Answer text domain s v pc m false := by
  let r := pushBalance rv w work.remaining.toNat
  obtain ⟨cost, left, held, source, length⟩ := balanceFields work.remaining.toNat size small
  have current : Frame domain v r pc m := frame.keep held (fun _ _ _ => rfl)
  have := data.room
  have := frame.stack.top
  have := frame.stack.fits 2
  have next : Link.AtPC text domain s (fuel+4)
      (if work.remaining.toNat < VM.units len then start+71 else start+221) r m := by
    apply hit.then_segment image (by decide)
    rw [code.fee, machine, show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.left ?_
    change Link.Reaches _ (if r 13 < r 12 then _ else _) _ _
    change r 12 = VM.units len at cost
    change r 13 = _ at left
    rw [left, cost]
    split <;> exact Link.Reaches.tail _ _ _ _
  split
  · rename_i enough
    rw [if_neg (by omega)] at next
    let t := pushReceipt rv r work.spent.toNat p
    obtain ⟨spent, remaining, mach, select, pointer, n⟩ := receiptFields rv r work.spent.toNat p
    have eq : r 10 = v 10 := source.trans machine
    have active : Frame domain v t pc m := by
      unfold t pushReceipt
      iterate 5 refine Frame.put ?_ _ _ (by decide)
      exact current
    have value : t 19 = rv.plus op (2^64-1) := select.trans (congrArg (rv.plus · (2^64-1)) kind)
    refine ⟨t, active.keep (.refl _) (fun i _ hi => receipt_outside _ _ _ _
      (by have := data.above; omega)), deques, bank, pointer, n.trans length, value, ?_⟩
    apply next.then_segment image (by decide)
    rw [code.paid, eq, current.sp,
      show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.spent
      (.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) ptr ?_)
    dsimp only
    rw [mach, eq, show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    have debit : rv.low (t 14) = (bodyCost work (VM.units len)).spent.toNat := by
      unfold t
      rw [spent, show r 12 = VM.units len from cost]
      exact PolicyOp.addPrice _ (Nat.lt_of_le_of_lt enough work.remaining.toNat_lt)
    have balance : rv.low (t 13) = (bodyCost work (VM.units len)).remaining.toNat := by
      unfold t
      rw [remaining, show r 13 = work.remaining.toNat from left, show r 12 = VM.units len from cost]
      exact sub_units _ enough
    exact Link.Reaches.store debit (Link.Reaches.store balance (.tail _ _ _ _))
  rename_i short
  rw [if_pos (by omega)] at next
  exact current.abort layout image next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
