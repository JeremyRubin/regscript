import ExecBankEditReadCode

/-! A full deque fails before the source is charged or the cursor moves. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open WalkBatch CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {s back : Cpu} {m a z : RAM} {v w t u : Registers}
  {start fuel pc pool row ptr len n first count arena lengths workspace width reg id age : Nat}
  {b : ReleaseDirectory.Bank} {xs : List UInt8} {work : Work}

variable {entry : Nat}

private theorem EditReadCode.selectSlot (code : EditReadCode (loadLinked text 0) start entry)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+153) w m)
    (frame : Frame domain v w pc m) (deques : w 8 = pool) (dst : w 13 = v 13)
    (input : EditSource domain v m pool workspace width reg len) :
    ∃ f t, Frame domain v t pc m ∧ t 10 = w 10 ∧ t 13 = reg ∧ t 8 = w 8 ∧ t 9 = w 9 ∧
      Link.AtPC text domain s f (if BankOp.dirty m pool reg then start+157 else start+348) t m := by
  have := input.room
  let flags := readLE m 2 (pool+1874)
  let t := flagRegs rv w 11 13 flags
  have bit : t 11 = (BankOp.dirty m pool reg).toNat := by
    change rv.mask (rv.shift flags (w 13)) 1 = (BankOp.dirty m pool reg).toNat
    rw [dst,input.dst]; exact input.mask
  refine ⟨fuel+4,t,?_,rfl,dst.trans input.dst,rfl,rfl,?_⟩
  · unfold t flagRegs
    iterate 3 apply Frame.put _ _ _ (by decide)
    exact frame
  apply hit.then_segment image (by decide)
  rw [code.dirty,deques,show rv.plus pool 1874 = pool+1874 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load input.flags (show readLE m 2 (pool+1874) = flags from rfl) ?_
  change Link.Reaches _ (if t 11 = 0 then _ else _) _ _
  rw [bit]
  cases BankOp.dirty m pool reg <;> exact Link.Reaches.tail _ _ _ _

theorem EditReadCode.pushFront (code : EditReadCode (loadLinked text 0) start entry)
    (layout : Layout (loadLinked text 0) start) (resident : ResidentCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+146) w m)
    (active : Active domain v w pc m id 7 pool) (small : id < 64)
    (data : SourceOp.Row domain m (pool+24 * id) arena b first count)
    (input : EditSource domain v m pool workspace width reg len) :
    if count < b.capacity then
      let a := span v m (selected m pool workspace width reg) len
      ∃ f t, EditReady domain v t pc a pool (pool+24 * id) true 0 len ∧
        Link.AtPC text domain s f (feePC start true) t a
    else PolicyOp.Answer text domain s v pc m false := by
  have := data.room
  have := data.small
  have := data.live
  have := input.machine
  obtain ⟨r,frame,_,startRow⟩ := code.selectRow image true hit active.toFrame
    active.deques active.bank active.machine active.dst small input.room
  change Link.AtPC _ _ _ _ (start+150) r m at startRow
  let z := put (put r 11 b.capacity) 12 count
  have next : Link.AtPC text domain s (fuel+4+3)
      (if count = b.capacity then start+71 else start+153) z m := by
    apply startRow.then_segment image (by decide)
    rw [code.free,show r 9 = pool+24 * id from frame.descriptor,
      show rv.plus (pool+24 * id) 4 = pool+24 * id+4 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (pool+24 * id) 12 = pool+24 * id+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.capacity ?_
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.countEq ?_
    dsimp only
    rw [show rv.signed 32 b.capacity = b.capacity from if_pos (by omega),
      show rv.signed 32 count = count from if_pos (by omega)]
    change Link.Reaches _ (if count = b.capacity then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have here : Frame domain v z pc m :=
    (frame.toFrame.put 11 _ (by decide)).put 12 _ (by decide)
  split
  · rename_i free
    rw [if_neg (by omega)] at next
    obtain ⟨_,_,live,mach,dst,baseEq,rowEq,chosen⟩ :=
      code.selectSlot image next here frame.deques frame.dst input
    obtain ⟨f,t,done,machine,bank,row,_,_,size,exit⟩ :=
      resident.read image true chosen live (mach.trans frame.machine)
        dst (baseEq.trans frame.deques) input
    exact ⟨f,t,⟨done,machine,bank.trans (baseEq.trans frame.deques),
      row.trans (rowEq.trans frame.descriptor),size,by simp⟩,exit⟩
  rw [if_pos (by omega)] at next
  exact here.abort layout image next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
