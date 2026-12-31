import ExecSegmentStreamCode

/-! The workspace test precedes the selector price check. Once it takes
  the resident path, the same two debits and selector loop apply. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel ptr : Nat} {work : Work}

theorem streamArgs.preserved (v : Registers) : Preserved v (streamArgs v) :=
  ((Preserved.put_reg v 12 (v 13) rfl).trans (.put_reg _ 13 (v 14) rfl)).trans
    (.put_reg _ 14 (v 12) rfl)

theorem Frame.reorder (frame : Frame .stream domain v w pc m) :
    Frame .stream domain (streamArgs v) w pc m := by
  have stack := frame.stack
  refine ⟨⟨?_, stack.link, stack.room, stack.mapped⟩, frame.sp, ?_, ?_⟩
  · intro i
    unfold streamArgs RV64.put
    repeat first | exact stack.fits _ | split
  · intro i fixed sp outside
    exact (frame.fixed i fixed sp outside).trans (streamArgs.preserved _ _ fixed).symm
  intro x present
  have := (show ∀ x ∈ Form.stream.slots, x.1 < 12 ∨ 14 < x.1 by decide) x present
  have eq : streamArgs v x.1 = v x.1 := by
    unfold streamArgs RV64.put
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  exact (frame.stored x present).trans eq.symm

structure Resident (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) :
    Prop extends Frame .stream domain v w pc m where
  machine : w 8 = v 10
  dest : w 9 = v 13
  count : w 19 = v 14
  parts : w 18 = v 12
  reader : w 20 = v 11

theorem StreamEntry.resident (code : StreamEntry (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+10) (put v 2 (Form.stream.base v)) m)
    (frame : Frame .stream domain v (put v 2 (Form.stream.base v)) pc m)
    (machine : Mapped domain 8 (v 10)) (pointer : readLE m 8 (v 10) = ptr)
    (workspace : Mapped domain 8 ptr) (room : ptr < 2^64) (external : readLE m 8 ptr = 0) :
    ∃ t, Resident domain (streamArgs v) t pc m ∧
      Link.AtPC text domain s (fuel+8) (start+85) t m := by
  let w := put v 2 (Form.stream.base v)
  have fits := frame.stack.fits
  refine ⟨streamSetup rv w ptr 0, ⟨?_, Nat.mod_eq_of_lt (fits 10), Nat.mod_eq_of_lt (fits 14),
    Nat.mod_eq_of_lt (fits 12), Nat.mod_eq_of_lt (fits 13), Nat.mod_eq_of_lt (fits 11)⟩, ?_⟩
  · unfold streamSetup
    iterate 7 refine Frame.put ?_ _ _ (by decide)
    exact frame.reorder
  apply hit.then_segment image (by decide)
  rw [code.test, show put v 2 (Form.stream.base v) 10 = v 10 from rfl,
    show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (fits 10)]
  refine Link.Reaches.load machine pointer ?_
  rw [show rv.plus ptr 0 = ptr from Nat.mod_eq_of_lt room]
  exact Link.Reaches.load workspace external (.tail _ _ _ _)

theorem StreamEntry.enter (code : StreamEntry (loadLinked text 0) start)
    (charge : ChargeCode (loadLinked text 0) (start+73) .stream)
    (layout : Layout (loadLinked text 0) (start+73) .stream) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+85) w m)
    (frame : Resident domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work)
    (above : v 2 ≤ v 13) (below : v 13+8 ≤ v 10) :
    Started .stream text domain s v pc (start+73) m work := by
  let r := put w 10 (rv.plus 0 64)
  have held : Frame .stream domain v r pc m := frame.toFrame.put 10 _ (by decide)
  have cap := code.cap rv w
  dsimp only at cap
  rw [frame.count, show put w 10 (rv.plus 0 64) 10 = 64 from rfl] at cap
  by_cases large : 64 < v 14
  · rw [if_pos large] at cap
    rw [Started, if_pos (.inl large)]
    exact held.abort layout image (hit.then_tail image (by decide) cap)
  rw [if_neg large] at cap
  have small := Nat.le_of_not_gt large
  have next : Link.AtPC text domain s (fuel+2) (start+87) r m :=
    hit.then_tail image (by decide) cap
  let t := streamPrice rv r work.remaining.toNat
  have kept : Frame .stream domain v t pc m := by
    unfold t streamPrice
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact held
  have price : t 11 = VM.units (v 14) := by
    change rv.shift (rv.plus (w 19) 7) 3 = _
    rw [frame.count, entryPrice small]
  have left : t 10 = rv.signed 32 work.remaining.toNat := rfl
  have step : Link.AtPC text domain s (fuel+2+4)
      (if VM.units (v 14) ≤ work.remaining.toNat then start+91 else start+136) t m := by
    have := data.room
    apply next.then_segment image (by decide)
    rw [code.price, show r 8 = v 10 from frame.machine,
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.left ?_
    dsimp only
    simp only [show streamPrice rv r work.remaining.toNat 10 = _ from left,
      show streamPrice rv r work.remaining.toNat 11 = _ from price,
      ← Nat.not_le, canPay work.remaining small, ite_not]
    split <;> exact .tail _ _ _ _
  by_cases short : work.remaining.toNat < VM.units (v 14)
  · rw [if_neg (Nat.not_le_of_lt short)] at step
    rw [Started, if_pos (.inr short)]
    exact kept.abort layout image step
  have enough := Nat.le_of_not_gt short
  rw [if_pos enough] at step
  exact charge.funded layout image step kept data frame.machine frame.dest frame.count
    frame.parts frame.reader left price enough small above below

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
