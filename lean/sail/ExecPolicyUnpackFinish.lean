import ExecPolicyUnpackState

/-! Only a successful UNPACK conversion can reach this debit.
  The policy frame survives the call to write_word, which returns
  directly to the shared policy epilogue. -/
namespace RegScript.RV64.SailProof.PolicyOp.Unpack

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 120000

open Verifier WalkBatch WalkBatch.Preflight.Replay CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {pc policy word fuel size : Nat} {work : Work} {x : UInt64}

private theorem Finish.call (code : Finish (loadLinked text 0) policy word)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+1019) w m)
    (live : Live domain v w pc m) (value : w 18 = x.toNat) :
    Size.AtWord text domain s v pc word m x.toNat := by
  have setup := code.args rv w
  rw [Unary.arguments, live.machine, live.dest, value,
    show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (live.stack.fits 10),
    show rv.plus (v 13) 0 = v 13 from Nat.mod_eq_of_lt (live.stack.fits 13),
    show rv.plus x.toNat 0 = x.toNat from Nat.mod_eq_of_lt x.toNat_lt] at setup
  let t := put (put (put (put w 10 (v 10)) 11 (v 13)) 12 x.toNat) 1 (address (policy+1024))
  have reached : Link.AtPC text domain s (fuel+3+2) word t m :=
    (hit.then_tail image (by decide) setup).then_tail image (by decide)
      (Replay.direct_call code.target _)
  have held : Frame domain v t pc m := by
    unfold t
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact live.toFrame
  refine ⟨policy+1024, _, t, reached, Size.AtWord.fits reached held.stack.fits ?_,
    rfl, rfl, rfl, rfl, Nat.le_of_eq held.sp.symm, by rw [held.sp, ← held.stack.top]; omega, ?_⟩
  · exact fun i away => held.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)
  rintro r ok back ⟨_, u, kept, status, out⟩ same
  have frame := held.keep kept (fun i lo hi => same i
    (Nat.le_trans (Nat.le_of_eq held.sp) (Nat.le_trans (Nat.le_add_right _ 576) lo)) hi)
  exact frame.answer layout image (out.then_tail image (by decide) (code.resume u)) status

private theorem Finish.pay (code : Finish (loadLinked text 0) policy word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1014) w m)
    (live : Live domain v w pc m) (data : VerifyMachine domain v m work)
    (price : w 10 = packFee size) (left : w 11 = work.remaining.toNat)
    (enough : packFee size ≤ work.remaining.toNat) :
    Link.AtPC text domain s (fuel+5) (policy+1019)
      (paid rv w work.spent.toNat) (receipt v m (bodyCost work (packFee size))) := by
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.debit, live.machine,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.spent ?_
  have fields (op : Alu) : paid op w work.spent.toNat 10 =
      op.plus (op.signed 32 work.spent.toNat) (w 10) ∧
      paid op w work.spent.toNat 11 = op.subWord (w 11) (w 10) := ⟨rfl, rfl⟩
  dsimp only
  rw [(fields rv).1, (fields rv).2, left, price]
  have small : packFee size ≤ 32 := by unfold packFee; split <;> decide
  exact Link.Reaches.store (add_units work.spent small)
    (.store (sub_units work.remaining enough) (.tail _ _ _ _))

theorem Finish.run (code : Finish (loadLinked text 0) policy word)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (data : VerifyMachine domain v m work)
    (ready : Prepared text domain s v pc policy m (packFee size) x) :
    if work.remaining.toNat < packFee size then Answer text domain s v pc m false
    else Size.AtWord text domain s v pc word (receipt v m (bodyCost work (packFee size))) x.toNat := by
  obtain ⟨n, t, live, price, value, hit⟩ := ready
  have := data.room
  have := data.above
  let u := put t 11 work.remaining.toNat
  have check : Link.AtPC text domain s (n+2)
      (if work.remaining.toNat < packFee size then policy+854 else policy+1014) u m := by
    apply hit.then_segment image (by decide)
    rw [code.balance, live.machine, show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.left ?_
    dsimp only
    rw [price]
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Live domain v u pc m := live.put _ _ (by decide)
  split
  · rename_i short
    rw [if_pos short] at check
    exact held.toFrame.abort layout image check
  rename_i enough
  rw [if_neg enough] at check
  have next := code.pay image check held data price rfl (Nat.le_of_not_lt enough)
  have fixed : Preserved u (paid rv u work.spent.toNat) := by
    unfold paid
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  exact code.call layout image next
    ⟨held.toFrame.keep fixed (fun i lo hi => receipt_outside _ _ _ _ (by omega)),
      held.machine, held.dest⟩ value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Unpack
