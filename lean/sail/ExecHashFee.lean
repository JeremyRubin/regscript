import ExecHashFrame
import ExecPolicyVerifyCharge
import ExecHashCounters

/-! HASH charges padded blocks plus the units of the expanded span
  count. The compiled code reuses s2 for the padded block count and
  loads the service table pointer before storing either receipt word. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open WalkBatch CSource.Charge

def vectorPrice (op : Alu) (w : Registers) (left : Nat) :=
  let t := put (put w 11 (op.plus (w 10) 72)) 10 left
  let t := put t 18 (op.right (t 11) 6)
  let t := put t 11 (op.plus (w 12) 7)
  let t := put t 11 (op.right (t 11) 3)
  put t 11 (op.plus (t 18) (t 11))

def vectorDebit (op : Alu) (w : Registers) (spent table : Nat) :=
  let t := put (put w 14 (op.signed 32 spent)) 13 table
  put (put t 10 (op.subWord (w 10) (w 11))) 11 (op.plus (t 14) (w 11))

structure FeeCode (code : List Insn) (start : Nat) : Prop where
  price : ∀ op w, runSegment code op 7 (start+219) w =
    .read 4 (op.plus (w 9) 20) fun left =>
      let t := vectorPrice op w left
      if t 10 < t 11 then .tail (address (start+287)) t else .tail (address (start+226)) t
  pay : ∀ op w, runSegment code op 6 (start+226) w =
    .read 4 (op.plus (w 9) 16) fun spent =>
    .read 8 (op.plus (w 9) 8) fun table =>
      let t := vectorDebit op w spent table
      .write 4 (op.plus (w 9) 16) (op.low (t 11)) <|
      .write 4 (op.plus (w 9) 20) (op.low (t 10)) <|
        .tail (address (start+232)) t

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel size n cost table : Nat} {work : Work}

private theorem vectorPrice.amounts (left : Nat)
    (sizeEq : w 10 = size) (countEq : w 12 = n) (room : size ≤ 1024) (bound : n ≤ 64) :
    vectorPrice rv w left 18 = VM.blocks size ∧
    vectorPrice rv w left 11 = VM.blocks size + VM.units n := by
  have fields (op : Alu) : vectorPrice op w left 18 = op.right (op.plus (w 10) 72) 6 ∧
      vectorPrice op w left 11 =
        op.plus (op.right (op.plus (w 10) 72) 6) (op.right (op.plus (w 12) 7) 3) :=
    ⟨rfl, rfl⟩
  have tags : rv.right (rv.plus n 7) 3 = VM.units n := by
    rw [show rv.plus n 7 = n+7 from Nat.mod_eq_of_lt (by omega)]
    exact Nat.shiftRight_eq_div_pow _ _
  rw [(fields rv).1, (fields rv).2, sizeEq, countEq, tags,
    Preflight.hashReceipt.padding (by omega)]
  exact ⟨rfl, Nat.mod_eq_of_lt (by unfold VM.blocks VM.units; omega)⟩

private theorem FeeCode.debit (code : FeeCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+226) w m)
    (machine : w 9 = v 10) (data : PolicyOp.VerifyMachine domain v m work)
    (left : w 10 = work.remaining.toNat) (price : w 11 = cost)
    (funded : cost ≤ work.remaining.toNat) (ptr : readLE m 8 (v 10+8) = table) :
    Link.AtPC text domain s (fuel+6) (start+232) (vectorDebit rv w work.spent.toNat table)
      (receipt v m (bodyCost work cost)) := by
  have fields (op : Alu) :
      vectorDebit op w work.spent.toNat table 11 = op.plus (op.signed 32 work.spent.toNat) (w 11) ∧
      vectorDebit op w work.spent.toNat table 10 = op.subWord (w 10) (w 11) := ⟨rfl, rfl⟩
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.pay, machine, show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 8 = v 10+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.spent ?_
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) ptr ?_
  dsimp only
  rw [(fields rv).1, (fields rv).2, left, price]
  exact Link.Reaches.store (PolicyOp.addPrice work.spent (Nat.lt_of_le_of_lt funded work.remaining.toNat_lt))
    (.store (sub_units work.remaining funded) (.tail _ _ _ _))

private theorem FeeCode.priceTest (code : FeeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+219) w m)
    (machine : w 9 = v 10) (data : PolicyOp.VerifyMachine domain v m work)
    (price : vectorPrice rv w work.remaining.toNat 11 = cost) :
    Link.AtPC text domain s (fuel+7)
      (if work.remaining.toNat < cost then start+287 else start+226)
      (vectorPrice rv w work.remaining.toNat) m := by
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.price, machine, show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.left ?_
  dsimp only
  rw [show vectorPrice rv w work.remaining.toNat 10 = work.remaining.toNat from rfl, price]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem vectorPrice.frame (frame : Frame domain v w pc m) (op : Alu) (left : Nat) :
    Frame domain v (vectorPrice op w left) pc m := by
  unfold vectorPrice
  iterate 6 refine Frame.put ?_ _ _ (by decide)
  exact frame

private theorem vectorDebit.frame (frame : Frame domain v w pc m) (op : Alu) (spent table : Nat)
    (above : v 2 ≤ v 10) (fee : Work) :
    Frame domain v (vectorDebit op w spent table) pc (receipt v m fee) := by
  have held : Preserved w (vectorDebit op w spent table) := by
    unfold vectorDebit
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  exact frame.keep held (fun i lo hi => receipt_outside _ _ _ _ (by omega))

private theorem FeeCode.checked (code : FeeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+219) w m)
    (active : Active domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work)
    (sizeEq : w 10 = size) (countEq : w 12 = n) (room : size ≤ 1024) (bound : n ≤ 64) :
    ∃ t, Frame domain v t pc m ∧ t 19 = w 19 ∧ t 9 = v 10 ∧ t 8 = v 13 ∧ t 12 = n ∧
      t 18 = VM.blocks size ∧ t 10 = work.remaining.toNat ∧ t 11 = VM.blocks size + VM.units n ∧
      Link.AtPC text domain s (fuel+7)
        (if work.remaining.toNat < VM.blocks size + VM.units n then start+287 else start+226) t m := by
  obtain ⟨blocks, amount⟩ := vectorPrice.amounts work.remaining.toNat sizeEq countEq room bound
  exact ⟨vectorPrice rv w work.remaining.toNat, vectorPrice.frame active.toFrame rv work.remaining.toNat,
    rfl, active.machine, active.dst, countEq, blocks, rfl, amount, code.priceTest image hit active.machine data amount⟩

private theorem FeeCode.paid (code : FeeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+226) w m)
    (frame : Frame domain v w pc m) (machine : w 9 = v 10) (dst : w 8 = v 13)
    (count : w 12 = n) (blocks : w 18 = VM.blocks size) (data : PolicyOp.VerifyMachine domain v m work)
    (left : w 10 = work.remaining.toNat) (price : w 11 = cost)
    (funded : cost ≤ work.remaining.toNat) (ptr : readLE m 8 (v 10+8) = table) :
    let a := receipt v m (bodyCost work cost)
    ∃ t, Frame domain v t pc a ∧ t 19 = w 19 ∧ t 9 = v 10 ∧ t 8 = v 13 ∧ t 13 = table ∧
      t 12 = n ∧ t 18 = VM.blocks size ∧ Link.AtPC text domain s (fuel+6) (start+232) t a := by
  have paid := code.debit image hit machine data left price funded ptr
  exact ⟨vectorDebit rv w work.spent.toNat table,
    vectorDebit.frame frame rv work.spent.toNat table data.above (bodyCost work cost),
    rfl, machine, dst, rfl, count, blocks, paid⟩

theorem FeeCode.charge (code : FeeCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+219) w m)
    (active : Active domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work)
    (sizeEq : w 10 = size) (countEq : w 12 = n) (room : size ≤ 1024) (bound : n ≤ 64)
    (ptr : readLE m 8 (v 10+8) = table) :
    if work.remaining.toNat < VM.blocks size + VM.units n then
      PolicyOp.Answer text domain s v pc m false
    else
      let a := receipt v m (bodyCost work (VM.blocks size + VM.units n))
      ∃ t, Frame domain v t pc a ∧ t 19 = w 19 ∧ t 9 = v 10 ∧ t 8 = v 13 ∧ t 13 = table ∧
        t 12 = n ∧ t 18 = VM.blocks size ∧ Link.AtPC text domain s (fuel+13) (start+232) t a := by
  obtain ⟨t, held, reg, machine, dst, count, blocks, left, price, next⟩ :=
    code.checked image hit active data sizeEq countEq room bound
  split
  · rename_i short
    rw [if_pos short] at next
    exact held.abort layout image next
  rename_i enough
  rw [if_neg enough] at next
  rw [← reg]
  exact code.paid image next held machine dst count blocks data left price (Nat.le_of_not_gt enough) ptr

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
