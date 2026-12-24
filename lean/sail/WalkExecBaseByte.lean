import WalkExecBaseEntry
import ExecBaseByteCode
import WalkExecControlCode
import WalkExecCallee

/-! Use the active range as the operand source for READ, SIGHASH
  and packed DIGITS. If the header is last in the range, follow the
  rejection through both caller frames and the cleanup call. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

open BatchId Verifier CSource.Charge

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr start owner count base byte : Nat}
  {program : List UInt8} {work : Work} {calls : UInt32} {b : UInt8}
  {cur : Suspended} {fs : List Suspended} {bs : List UInt8}

structure BaseReads (text bytes : List Nat) (addr start base byte : Nat) : Prop
    extends BaseDispatch text bytes addr start base where
  code : BaseOp.ByteCode (loadLinked text 0) base byte
  leaf : Link.Leaf text byte rsByteBytes

theorem firstByteRoute (family : BaseOp.firstByte (b.toNat / 16)) : handler b = 206 := by
  apply (baseRoute b).mpr
  refine ⟨?_, ?_⟩
  · rcases family with h | h | h <;> rw [h] <;> decide
  rintro rfl
  revert family
  unfold BaseOp.firstByte
  decide

theorem Instruction.baseByte
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs b bs)
    (code : BaseReads text bytes addr start base byte) (entry : DequeCaller domain v caller pc)
    (room : 1728 ≤ v 2) (family : BaseOp.firstByte (b.toNat / 16))
    (head : cur.rest program = bs) :
    ∃ t u fuel, let a := BaseOp.saved t m
      let kind := b.toNat / 16
      let z := BaseOp.readRAM t (BaseOp.bytePos kind) cur.len bs a
      WalkCaller domain v w t caller pc a site owner ∧ BaseArgs v t start b ∧
      BaseOp.ByteBack domain t u (start+356) z bs ∧
      Link.AtPC text domain s fuel (base+BaseOp.byteSite kind+4) u z := by
  obtain ⟨t, _, _, frame, args, state, active, hit⟩ :=
    step.baseEntry code.toBaseDispatch entry room (firstByteRoute family)
  obtain ⟨abi, input⟩ := step.call.active step.args entry state.driver
  have rd : t 11 = w 12 := args.reader.trans step.call.reader.symm
  rw [head, ← rd] at input
  have := args.reader
  have := args.sp
  have := entry.room
  have eq := args.machine.trans entry.machine
  have packed : BaseOp.Packed domain t (BaseOp.saved t m) := by
    refine ⟨by omega, fun k lo hi => entry.mapped k (by omega) (by omega), ?_⟩
    rw [args.machine, state.budget.pool]
    unfold poolBase
    omega
  obtain ⟨u, _, back, done⟩ := code.code.first code.leaf family hit active packed
    (by omega) (by rw [rd]; exact abi.header) (fun _ => abi.program) input
  exact ⟨t, u, _, frame, args, back, done⟩

theorem Instruction.missingBaseByte
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs b [])
    (code : BaseReads text bytes addr start base byte) (finish : ExecFinish text site start)
    (entry : DequeCaller domain v caller pc) (room : 1728 ≤ v 2)
    (family : BaseOp.firstByte (b.toNat / 16)) (empty : cur.rest program = []) :
    FailedRange text domain s v caller pc m site owner := by
  obtain ⟨t, _, _, frame, args, back, hit⟩ := step.baseByte code entry room family empty
  obtain ⟨u, _, kept, value, done⟩ :=
    code.code.empty finish.image code.entry.toLayout family back hit
  have status := frame.baseReturn code.toBaseCode kept done
  rw [value] at status
  have stack := args.stack entry room
  have := stack.top
  have := args.sp
  have same : VisitWrites v (BaseOp.saved t m) m :=
    fun k away _ => BaseOp.saved.keep stack.room (by omega)
  exact ⟨_, same.range, (status.failed finish.status finish.image (by decide) (by decide)).free
    finish.status finish.exit finish.image⟩

open Native.Execute

theorem AtRange.missingBaseByte {frames : List Saved} {ids : List Nat}
    (before : AtRange text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls)
    (code : BaseReads text bytes addr start base byte) (finish : ExecFinish text site start)
    (headers : Headers text bytes addr start) (entry : DequeCaller domain v caller pc)
    (room : 1728 ≤ v 2) (family : BaseOp.firstByte (b.toNat / 16))
    (head : cur.rest program = [b]) :
    FailedRange text domain s v caller pc m site owner := by
  by_cases empty : work.remaining.toNat = 0
  · have size := CSource.Reader.unread_length
      (before.1.2.driver.data.source before.1.2.driver.bounds).live
    change (cur.rest program).length = cur.len-cur.pos at size
    rw [head, List.length_cons] at size
    exact before.1.depleted finish headers.cost entry (by omega) empty
  obtain ⟨_, _, step, paid, _⟩ := before.1.paid headers entry before.2 head
    (basePending (firstByteRoute family)) empty
  have failed := step.missingBaseByte code finish entry room family (Suspended.rest_after head)
  exact failed.prepend paid.control.range

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
