import ExecJoinRead

/-! After checking the output size JOIN rounds up to eight-byte
  units. Both receipt words are written before the second loop. -/
namespace RegScript.RV64.SailProof.BaseOp.Join

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 180000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w u t : Registers} {m a : RAM}
  {text : List Nat} {pc start segments writer fuel i n total : Nat} {work : Work}
  {x pre : Bytes} {xs : List Bytes}

theorem Parts.charged (parts : Parts domain v m xs) (top : base v+1648 = v 2)
    (above : v 2 ≤ v 10) (fee : Work) : Parts domain v (receipt v m fee) xs := by
  have same (k : Nat) := receipt_outside v m fee k
  refine ⟨parts.bound, (read_same _ _ (fun k lo hi => same k (by omega))).trans parts.count,
    parts.items.keep top above (by simpa using parts.bound) (fun k _ => same k)⟩

private theorem feeUnits (w : Registers) (size : w 18 = total) (bound : total ≤ 520) (left : Nat) :
    balance rv w left 12 = VM.units total := by
  change (add (w 18) 7 >>> 3) = _
  rw [size, show add total 7 = total+7 from Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  rfl

private theorem checkFee (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+330) w m)
    (machine : w 8 = v 10) (data : PolicyOp.VerifyMachine domain v m work)
    (size : w 18 = total) (bound : total ≤ 520) :
    Link.AtPC text domain s (fuel+4)
      (if work.remaining.toNat < VM.units total then start+334 else start+336)
      (balance rv w work.remaining.toNat) m := by
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.fee, machine, show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.left ?_
  dsimp only
  rw [feeUnits w size bound, show balance rv w work.remaining.toNat 11 = work.remaining.toNat from rfl]
  split <;> split <;> first | omega | exact Link.Reaches.tail _ _ _ _

private theorem debit.fields {fee : Nat} (w : Registers)
    (left : w 11 = work.remaining.toNat) (cost : w 12 = fee) (funded : fee ≤ work.remaining.toNat) :
    rv.low (debit rv w work.spent.toNat 12) = (bodyCost work fee).spent.toNat ∧
    rv.low (debit rv w work.spent.toNat 11) = (bodyCost work fee).remaining.toNat := by
  have fields (op : Alu) : debit op w work.spent.toNat 12 =
      op.plus (op.signed 32 work.spent.toNat) (w 12) ∧
      debit op w work.spent.toNat 11 = op.subWord (w 11) (w 12) := ⟨rfl, rfl⟩
  rw [(fields rv).1, (fields rv).2, left, cost]
  exact ⟨PolicyOp.addPrice _ (Nat.lt_of_le_of_lt funded work.remaining.toNat_lt),
    sub_units work.remaining funded⟩

private theorem payFee {fee : Nat} (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+336) w m)
    (machine : w 8 = v 10) (data : PolicyOp.VerifyMachine domain v m work)
    (left : w 11 = work.remaining.toNat) (cost : w 12 = fee)
    (funded : fee ≤ work.remaining.toNat) :
    Link.AtPC text domain s (fuel+5) (start+341) (debit rv w work.spent.toNat)
      (receipt v m (bodyCost work fee)) := by
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.pay, machine, show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.spent ?_
  obtain ⟨spent, remaining⟩ := debit.fields w left cost funded
  exact Link.Reaches.store spent (Link.Reaches.store remaining (.tail _ _ _ _))

theorem Code.charge (code : Code (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+330) w m)
    (live : Live domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work)
    (count : w 10 = n) (size : w 18 = total) (bound : total ≤ 520) :
    if work.remaining.toNat < VM.units total then PolicyOp.Answer text domain s v pc m false
    else
      let a := receipt v m (bodyCost work (VM.units total))
      ∃ u k, Live domain v u pc a ∧ u 10 = n ∧ u 18 = total ∧
        Link.AtPC text domain s k (start+341) u a := by
  have next := checkFee code image hit live.machine data size bound
  let t := balance rv w work.remaining.toNat
  have held : Live domain v t pc m := by
    unfold t balance
    iterate 3 refine Live.set ?_ _ _ (by decide)
    exact live
  split
  · rename_i short
    rw [if_pos short] at next
    exact code.abort layout image next held
  rename_i enough
  rw [if_neg enough] at next
  have paid := payFee code image next held.machine data rfl (feeUnits w size bound _)
    (Nat.le_of_not_gt enough)
  have active : Live domain v (debit rv t work.spent.toNat) pc m := by
    unfold debit
    iterate 3 refine Live.set ?_ _ _ (by decide)
    exact held
  have := data.above
  refine ⟨_, _, ⟨active.keep (.refl _) ?_, active.machine, active.dest⟩, count, size, paid⟩
  exact fun k lo hi => receipt_outside _ _ _ k (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Join
