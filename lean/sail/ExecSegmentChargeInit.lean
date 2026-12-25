import ExecSegmentChargeExit

/-! A nonempty list spills the next pointer below the saved registers.
  An empty list skips the loop and reports a zero count immediately. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel n : Nat} {work : Work}

theorem ChargeCode.init (code : ChargeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+47) w m)
    (frame : Frame domain v w pc m)
    (machine : w 8 = v 10) (dest : w 9 = v 13) (count : w 18 = v 14)
    (parts : w 19 = v 12) (reader : w 20 = v 11) (room : v 12+24 < 2^64) :
    let a := storeLE m 8 (base v) (v 12+24)
    ∃ n t, Live domain v t pc a 0 0 ∧ Link.AtPC text domain s n (start+62) t a := by
  let t := initLoop rv w
  have held : Frame domain v t pc m := by
    unfold t initLoop
    iterate 6 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have first : t 21 = v 12+8 := by
    change rv.plus (w 19) 8 = _
    rw [parts]
    exact Nat.mod_eq_of_lt (by omega)
  have next : t 22 = v 12+24 := by
    change rv.plus (w 19) 24 = _
    rw [parts]
    exact Nat.mod_eq_of_lt room
  have saved : Frame domain v t pc (storeLE m 8 (base v) (v 12+24)) :=
    held.keep (.refl _) (fun k lo _ => store_outside _ _ _ _ _ (.inr lo))
  refine ⟨fuel+8, t, ⟨saved, machine, dest, count, parts, reader, first, next, rfl, rfl, rfl, rfl,
    read_store _ _ _ _ room⟩, ?_⟩
  have := frame.stack.top
  have := frame.stack.fits 2
  apply hit.then_segment image (by decide)
  rw [code.beginLoop, frame.sp, show rv.plus (base v) 0 = base v from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store next (.tail _ _ _ _)

theorem ChargeCode.funded (code : ChargeCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+39) w m)
    (frame : Frame domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work)
    (machine : w 8 = v 10) (dest : w 13 = v 13) (count : w 18 = v 14)
    (parts : w 12 = v 12) (reader : w 20 = v 11)
    (left : w 10 = rv.signed 32 work.remaining.toNat)
    (price : w 11 = VM.units (v 14)) (funded : VM.units (v 14) ≤ work.remaining.toNat)
    (room : v 12+24 < 2^64) (above : v 2 ≤ v 13) (below : v 13+8 ≤ v 10) :
    if v 14 = 0 then PolicyOp.Answer text domain s v pc (storeLE m 8 (v 13) 0) true
    else
      let a := storeLE (receipt v m (bodyCost work (VM.units (v 14)))) 8 (base v) (v 12+24)
      ∃ n t, Live domain v t pc a 0 0 ∧ Link.AtPC text domain s n (start+62) t a := by
  let t := debit rv (saveArgs rv w) work.spent.toNat
  have kept : Frame domain v t pc m := by
    unfold t debit saveArgs
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have saved : t 9 = v 13 := by
    change rv.plus (w 13) 0 = _
    rw [dest]
    exact Nat.mod_eq_of_lt (frame.stack.fits 13)
  have outputs : t 19 = v 12 := by
    change rv.plus (w 12) 0 = _
    rw [parts]
    exact Nat.mod_eq_of_lt (frame.stack.fits 12)
  obtain ⟨used, balance, signed⟩ := debit.fields (saveArgs rv w) left price funded
  have next : Link.AtPC text domain s (fuel+8) (if v 14 = 0 then start+214 else start+47) t
      (receipt v m (bodyCost work (VM.units (v 14)))) := by
    have := data.room
    apply hit.then_segment image (by decide)
    rw [code.collect, machine, show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega), count]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.spent ?_
    refine Link.Reaches.store used (Link.Reaches.store balance ?_)
    split <;> exact .tail _ _ _ _
  split
  · rename_i zero
    rw [if_pos zero, zero, show VM.units 0 = 0 from rfl, freeReceipt data] at next
    rw [zero, show VM.units 0 = 0 from rfl] at signed
    have eq : bodyCost work 0 = work := by simp [bodyCost, show Nat.toUInt32 0 = 0 from rfl]
    rw [eq] at signed
    exact code.zero layout image next kept data machine saved signed above below
  rename_i nonempty
  rw [if_neg nonempty] at next
  exact code.init image next (kept.charged data.above _) machine saved count outputs reader room

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
