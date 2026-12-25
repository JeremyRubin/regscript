import ExecBankReadEntry

/-! The linked reader publishes the borrowed span on both fee outcomes.
  Only an affordable read updates the receipt and returns success. -/
namespace RegScript.RV64.SailProof.BankOp.Read

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch CSource.Charge SourceOp

variable {text : List Nat} {domain : Nat → Prop} {m a z : RAM} {s : Cpu}
  {v w t u : Registers} {start pc fuel pool id workspace width len p helper writer : Nat}
  {row first fwd capacity count age arena lengths i j : Nat} {d : ReleaseDirectory.Bank}
  {work : Work} {bank : ReleaseMachine.Bank} {xs : Bytes}

theorem Code.stage (code : Code (loadLinked text 0) start helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+41) w m)
    (live : Live domain v w pc start m) (ptr : w 14 = p) (size : w 12 = len)
    (data : PolicyOp.VerifyMachine domain v m work) (small : len ≤ 520) :
    let a := span v m p len
    ∃ t, Live domain v t pc start a ∧ t 11 = work.remaining.toNat ∧ t 15 = VM.units len ∧
      Link.AtPC text domain s (fuel+6)
        (if VM.units len ≤ work.remaining.toNat then helper+49 else helper+47) t a := by
  intro a
  have := data.room
  have := live.stack.top
  have := live.stack.fits 2
  let r := put (put (put w 11 work.remaining.toNat) 15 (rv.plus len 7)) 15 (VM.units len)
  have active : Live domain v r pc start m := by
    unfold r
    iterate 3 refine Live.temp ?_ _ _ (by decide)
    exact live
  have current : Frame domain v r pc a :=
    active.toFrame.keep (.refl _) fun j lo _ => span.keep (by omega)
  have price : rv.right (rv.plus len 7) 3 = VM.units len := by
    change (add len 7 >>> 3) = _
    rw [show add len 7 = len+7 from Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    rfl
  refine ⟨r, ⟨current, active.machine, active.reg, active.saved, active.link, active.out⟩,
    rfl, rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.test, live.machine, show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.left ?_
  simp [put, ptr, size, price, live.out,
    show rv.plus (base v+16) 0 = base v+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v+16) 8 = base v+24 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl (Link.Reaches.store rfl ?_)
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Code.debit (code : Code (loadLinked text 0) start helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+49) w m)
    (live : Live domain v w pc start m) (data : PolicyOp.VerifyMachine domain v m work)
    (left : w 11 = work.remaining.toNat) (amount : w 15 = VM.units len)
    (enough : VM.units len ≤ work.remaining.toNat) :
    let a := receipt v m (bodyCost work (VM.units len))
    ∃ t, Frame domain v t pc a ∧ t 8 = v 13 ∧ t 18 = v 10 ∧
      Link.AtPC text domain s (fuel+7+1) (start+44) t a := by
  intro a
  let r := put w 12 (rv.signed 32 work.spent.toNat)
  let u := put r 11 (rv.subWord work.remaining.toNat (VM.units len))
  let t := put (put u 12 (rv.plus (r 12) (VM.units len))) 10 1
  have := data.room
  have := data.above
  have frame : Frame domain v t pc m := by
    unfold t u r
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact live.toFrame
  have back : Link.AtPC text domain s (fuel+7) (start+43) t a := by
    apply hit.then_segment image (by decide)
    rw [code.pay, live.machine,
      show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.spent ?_
    simp [put, live.machine, left, amount, live.target hit, dispatch_zero,
      show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store (PolicyOp.addPrice work.spent (Nat.lt_of_le_of_lt enough work.remaining.toNat_lt))
      (Link.Reaches.store (sub_units work.remaining enough) (Link.Reaches.tail _ _ _ _))
  have test := code.check t
  rw [if_neg (show t 10 ≠ 0 from Nat.one_ne_zero)] at test
  exact ⟨t, frame.keep (.refl _) (fun i _ hi => receipt_outside _ _ _ _ (by omega)),
    live.reg, live.saved, back.then_tail image (by decide) test⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Read
