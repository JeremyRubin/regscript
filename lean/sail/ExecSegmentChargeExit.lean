import ExecSegmentChargeMath

/-! The zero-selector path retains the first subtraction in a0.
  Other paths reload the balance before reporting the output count. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel n : Nat} {work : Work} {route : Route}

private theorem ChargeCode.payExit (code : ChargeCode (loadLinked text 0) start route)
    (layout : Layout (loadLinked text 0) start route.form) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+route.form.pay) w m)
    (frame : Frame route.form domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work)
    (machine : w 8 = v 10) (left : w 10 = rv.signed 32 work.remaining.toNat)
    (price : w 12 = n) (funded : n ≤ work.remaining.toNat) :
    PolicyOp.Answer text domain s v pc (receipt v m (bodyCost work n)) true := by
  let t := put (settle rv w work.spent.toNat) 10 (rv.plus 0 1)
  have paid : Frame route.form domain v t pc m := by
    unfold t settle
    iterate 4 refine Frame.put ?_ _ _ (.inl rfl)
    exact frame
  refine (paid.charged data.above (bodyCost work n)).answer layout image
    (fuel := fuel+7) ?_ rfl
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.pay, machine, show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.spent ?_
  obtain ⟨used, balance, _⟩ := settle.fields w left price funded
  exact Link.Reaches.store used (Link.Reaches.store balance (.tail _ _ _ _))

/-- On both paths, the caller receives the count before the final
    debit is checked. The failure path keeps the original balance. -/
theorem ChargeCode.finish (code : ChargeCode (loadLinked text 0) start route)
    (layout : Layout (loadLinked text 0) start route.form) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+route.form.report) w m)
    (frame : Frame route.form domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work)
    (machine : w 8 = v 10) (dest : w 9 = v 13) (total : w 11 = n) (bound : n ≤ 64)
    (left : w 10 = rv.signed 32 work.remaining.toNat)
    (above : v 2 ≤ v 13) (below : v 13+8 ≤ v 10) :
    let a := storeLE m 8 (v 13) n
    if work.remaining.toNat < VM.units n then PolicyOp.Answer text domain s v pc a false
    else PolicyOp.Answer text domain s v pc (receipt v a (bodyCost work (VM.units n))) true := by
  let a := storeLE m 8 (v 13) n
  let t := amount rv w
  have fields (op : Alu) : amount op w 12 = op.right (op.plus (w 11) 7) 3 ∧
      amount op w 13 = op.right (op.left (w 10) 32) 32 := ⟨rfl, rfl⟩
  have price : t 12 = VM.units n := by rw [show t 12 = _ from (fields rv).1, total, exitPrice bound]
  have step : Link.AtPC text domain s (fuel+6)
      (if work.remaining.toNat < VM.units n then start+route.form.fail else start+route.form.pay) t a := by
    apply hit.then_segment image (by decide)
    rw [code.report, dest, show rv.plus (v 13) 0 = v 13 from Nat.mod_eq_of_lt (frame.stack.fits 13)]
    dsimp only
    rw [(fields rv).2, (fields rv).1, total, left, exitPrice bound, unsigned]
    refine Link.Reaches.store rfl ?_
    split <;> split <;> first | omega | exact .tail _ _ _ _
  have held : Frame route.form domain v t pc m := by
    unfold t amount
    iterate 4 refine Frame.put ?_ _ _ (.inl rfl)
    exact frame
  have live : Frame route.form domain v t pc a := held.keep (.refl _)
    (fun k _ hi => store_outside _ _ _ _ _ (by omega))
  dsimp only
  split
  · rename_i short
    rw [if_pos short] at step
    exact live.abort layout image step
  rename_i enough
  rw [if_neg enough] at step
  have saved : PolicyOp.VerifyMachine domain v a work :=
    data.keep (fun k lo _ => store_outside _ _ _ _ _ (by omega))
  exact code.payExit layout image step live saved machine left price (Nat.le_of_not_gt enough)

theorem ChargeCode.exit (code : ChargeCode (loadLinked text 0) start route)
    (layout : Layout (loadLinked text 0) start route.form) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+41) w m)
    (frame : Frame route.form domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work)
    (machine : w 8 = v 10) (dest : w 9 = v 13) (total : readLE m 8 (route.form.base v+route.form.delta) = n) (bound : n ≤ 64)
    (above : v 2 ≤ v 13) (below : v 13+8 ≤ v 10) :
    let a := storeLE m 8 (v 13) n
    if work.remaining.toNat < VM.units n then PolicyOp.Answer text domain s v pc a false
    else PolicyOp.Answer text domain s v pc (receipt v a (bodyCost work (VM.units n))) true := by
  let t := put (put w 11 n) 10 (rv.signed 32 work.remaining.toNat)
  have next : Link.AtPC text domain s (fuel+3) (start+route.form.report) t m := by
    have := data.room
    apply hit.then_segment image (by decide)
    have := frame.stack.room
    have := frame.stack.top route.form
    have := route.form.bounds
    have := frame.stack.fits 2
    rw [code.load, machine, frame.sp,
      show rv.plus (route.form.base v) route.form.delta = route.form.base v+route.form.delta from Nat.mod_eq_of_lt (by omega), show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) total ?_
    exact Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega))
      data.left (.tail _ _ _ _)
  exact code.finish layout image next ((frame.put 11 _ (.inl rfl)).put 10 _ (.inl rfl))
    data machine dest rfl
    bound rfl above below

theorem ChargeCode.zero (code : ChargeCode (loadLinked text 0) start route)
    (layout : Layout (loadLinked text 0) start route.form) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+route.form.zero) w m)
    (frame : Frame route.form domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work)
    (machine : w 8 = v 10) (dest : w 9 = v 13) (left : w 10 = rv.signed 32 work.remaining.toNat)
    (above : v 2 ≤ v 13) (below : v 13+8 ≤ v 10) :
    PolicyOp.Answer text domain s v pc (storeLE m 8 (v 13) 0) true := by
  have next := hit.then_tail image (by decide) (code.empty rv w)
  have done := code.finish layout image next (frame.put 11 _ (.inl rfl)) data machine dest
    (n := 0) rfl (by decide) left above below
  have saved : PolicyOp.VerifyMachine domain v (storeLE m 8 (v 13) 0) work :=
    data.keep (fun k lo _ => store_outside _ _ _ _ _ (by omega))
  dsimp only at done
  rw [show VM.units 0 = 0 from rfl, if_neg (Nat.not_lt_zero _), freeReceipt saved] at done
  exact done

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
