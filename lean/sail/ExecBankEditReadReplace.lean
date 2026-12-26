import ExecBankEditReadCode

/-! BWRITE rejects an out-of-range age before calling read_cell.
  The saved age survives the call for newest-relative indexing. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open WalkBatch CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {s back : Cpu} {m a z : RAM} {v w t u : Registers}
  {start fuel pc pool row ptr len n first count arena lengths workspace width reg id age : Nat}
  {b : ReleaseDirectory.Bank} {xs : List UInt8} {work : Work}

variable {entry : Nat}

private theorem EditReadCode.callInput (code : EditReadCode (loadLinked text 0) start entry)
    (cell : ReadCellCode (loadLinked text 0) entry) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+43) w m)
    (frame : Frame domain v w pc m) (deques : w 8 = pool) (dst : w 13 = v 13)
    (machine : w 10 = v 10) (input : EditSource domain v m pool workspace width reg len) :
    let a := span v m (selected m pool workspace width reg) len
    ∃ f t, EditReady domain v t pc a pool (w 18) false (w 9) len ∧
      Link.AtPC text domain s f (feePC start false) t a := by
  intro a
  have := frame.stack.top
  have := frame.stack.fits 2
  have := input.index
  have := input.machine
  have := input.bounds
  let r := put (editInput rv w) 1 (address (start+48))
  have init := hit.then_tail image (by decide) (code.input rv w)
  have first : Link.AtPC text domain s (fuel+3+2) entry r m :=
    init.then_tail image (by decide) (Replay.direct_call code.call _)
  have here : Frame domain v r pc m := by
    unfold r editInput
    iterate 4 apply Frame.put _ _ _ (by decide)
    exact frame
  have idx : r 11 = reg := by
    change rv.plus (w 13) 0 = reg
    rw [dst,input.dst]; exact Nat.mod_eq_of_lt (by omega)
  have out : r 12 = base v+8 := by
    change rv.plus (w 2) 8 = _
    rw [frame.sp]; exact Nat.mod_eq_of_lt (by omega)
  have mach : r 19 = v 10 := by
    change rv.plus (w 10) 0 = _
    rw [machine]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨f,t,same,status,back⟩ :=
    cell.read image first input machine idx out (by omega) rfl code.room
  have live : Frame domain v t pc a := here.keep same (fun i lo _ => span.keep (by omega))
  have step := code.result rv t
  rw [if_neg (by omega)] at step
  have next := back.then_tail image (by decide) step
  have data : readLE a 8 (base v+16) = len :=
    (span.fields (v := v) (m := m) (p := selected m pool workspace width reg)
      (len := len) input.bounds.1 (by omega)).2
  refine ⟨f+1+1, put t 14 len, ⟨live.put 14 _ (by decide), (same 19 rfl).trans mach,
    (same 8 rfl).trans deques, same 18 rfl, rfl, fun _ => same 9 rfl⟩,?_⟩
  apply next.then_segment image (by decide)
  rw [code.load,live.sp,show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) data
    (.tail _ _ _ _)

theorem EditReadCode.replace (code : EditReadCode (loadLinked text 0) start entry)
    (layout : Layout (loadLinked text 0) start) (cell : ReadCellCode (loadLinked text 0) entry)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+37) w m)
    (active : Aged domain v w pc m id 6 pool age) (small : id < 64)
    (data : SourceOp.Row domain m (pool+24 * id) arena b first count)
    (input : EditSource domain v m pool workspace width reg len) :
    if age < count then
      let a := span v m (selected m pool workspace width reg) len
      ∃ f t, EditReady domain v t pc a pool (pool+24 * id) false age len ∧
        Link.AtPC text domain s f (feePC start false) t a
    else PolicyOp.Answer text domain s v pc m false := by
  have := data.room
  have := active.stack.top
  have := active.stack.fits 2
  obtain ⟨r,frame,held,startRow⟩ := code.selectRow image false hit active.toFrame
    active.deques active.bank active.machine active.dst small input.room
  change Link.AtPC _ _ _ _ (start+41) r m at startRow
  have ageEq : r 9 = age := (held rfl).trans active.age
  let z := put r 11 count
  have next : Link.AtPC text domain s (fuel+4+2)
      (if age ≥ count then start+71 else start+43) z m := by
    apply startRow.then_segment image (by decide)
    rw [code.live,show r 18 = pool+24 * id from frame.descriptor,ageEq,
      show rv.plus (pool+24 * id) 12 = pool+24 * id+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.countEq ?_
    change Link.Reaches _ (if age ≥ count then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have here : Frame domain v z pc m := frame.toFrame.put 11 _ (by decide)
  split
  · rw [if_neg (by omega)] at next
    obtain ⟨f,t,ready,out⟩ := code.callInput cell image next here frame.deques frame.dst frame.machine input
    rw [show z 18 = pool+24 * id from frame.descriptor,show z 9 = age from ageEq] at ready
    exact ⟨f,t,ready,out⟩
  rw [if_pos (by omega)] at next
  exact here.abort layout image next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
