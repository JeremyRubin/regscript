import WalkExecRepeatSlice
import WalkExecUnread
import WalkExecComplete
import WalkExecCallee
import WalkLoopBudget
import WalkExecArgHeader

/-! Run the dispatch, operand reads, body charge and push of REPEAT.
  Failure reaches the deque cleanup. Success reenters rs_walk_step at
  the first byte of the body with the enclosing calls still live. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : Prefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site}

theorem bodyCost.unit (work : Work) (n : Nat) :
    bodyCost (Batch.unitCost work) n = bodyCost work (n+1) := by
  have cast : (n+1).toUInt32 = 1+n.toUInt32 := by
    rw [Nat.add_comm]
    exact UInt32.ofNat_add 1 n
  unfold bodyCost Batch.unitCost
  rw [cast, UInt32.add_assoc]
  congr 1
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.sub_sub]

theorem BeforeArgs.control (same : BeforeArgs v a m) : ControlWrites v a m :=
  fun k sp fields fee _ => same k sp (by omega) fee

theorem AtWalk.paid {b : UInt8}
    (walk : AtWalk text domain s v caller pc m site start owner program count addr bytes
      work calls cur fs)
    (headers : Headers text bytes addr start) (entry : DequeCaller domain v caller pc)
    (data : LiveFrames v m cur frames ids)
    (head : cur.rest program = b::bs) (normal : Pending b)
    (funded : work.remaining.toNat ≠ 0) :
    ∃ w a, Instruction text domain s v w caller pc a site start owner program count addr bytes
      (Batch.unitCost work) (calls+1) (cur.afterId program) fs b bs ∧
      BeforeArgs v a m ∧ LiveFrames v a (cur.afterId program) frames ids := by
  obtain ⟨_, w, step, _, _⟩ := walk.instruction headers entry head normal funded
  let a := Batch.update w (consumed w cur.len b bs m) (Batch.unitCost work) (calls+1)
  have header := (step.call.consume step.args entry walk.2.driver head).1
  have paid : BeforeArgs v a m := fun k scratch cursor fee =>
    (Batch.update_outside _ _ _ _ k (by rw [step.call.machine]; exact fee)).trans
      (header k scratch cursor)
  have first : ReadStep v a m := fun k sp => paid k (by omega)
  have current := data.read (f := cur.afterId program) entry first rfl
  exact ⟨w, a, step, paid, current⟩

theorem AtWalk.repeatStart
    (walk : AtWalk text domain s v caller pc m site start owner program count addr bytes
      work calls cur fs)
    (headers : Headers text bytes addr start) (code : LoopStep text start reader)
    (driver : DriverCode text site start l) (finish : ExecFinish text site start)
    (entry : DequeCaller domain v caller pc) (data : LiveFrames v m cur frames ids)
    (head : cur.rest program = 0x50::bs) :
    if work.remaining.toNat = 0 ∨ 4 ≤ ids.length then
      FailedRange text domain s v caller pc m site owner
    else match readLoop bs with
      | none => FailedRange text domain s v caller pc m site owner
      | some x =>
        if x.width.toNat = 0 ∨ work.remaining.toNat-1 < VM.units x.width.toNat then
          FailedRange text domain s v caller pc m site owner
        else
          ∃ a, ControlWrites v a m ∧
            AtWalk text domain s v caller pc a site start owner program count addr bytes
              (bodyCost work (VM.units x.width.toNat+1)) (calls+1) (cur.repeatBody x) fs ∧
            LiveFrames v a (cur.repeatBody x) (x.enter cur.len frames ids).frames (0::ids) ∧
            readLE a 1 (v 10+65) = 1 := by
  by_cases empty : work.remaining.toNat = 0
  · have size := walk.2.driver.unread
    rw [head, List.length_cons] at size
    rw [if_pos (.inl empty)]
    exact walk.depleted finish headers.cost entry (by omega) empty
  obtain ⟨w, a, step, writes, current⟩ :=
    walk.paid headers entry data head repeat_pending empty
  have parsed := step.repeatRead code finish entry current.shared (Suspended.rest_after head)
  dsimp only at parsed
  by_cases full : 4 ≤ ids.length
  · rw [if_pos (.inr full)]
    rw [if_pos full] at parsed
    exact ⟨_, writes.control.range, parsed⟩
  rw [if_neg (not_or.mpr ⟨empty, full⟩)]
  rw [if_neg full] at parsed
  cases read : readLoop bs with
  | none =>
    rw [read] at parsed
    exact ⟨_, (step.call.loopRead step.args entry).range.trans writes.control.range, parsed⟩
  | some x =>
    rw [read] at parsed
    dsimp only at parsed ⊢
    rw [unit_remaining empty] at parsed
    split
    · rename_i reject
      rw [if_pos reject] at parsed
      exact ⟨_, (step.call.loopRead step.args entry).range.trans writes.control.range, parsed⟩
    rename_i ok
    rw [if_neg ok] at parsed
    obtain ⟨z, push, loop, state, live, flag⟩ :=
      step.repeatEnter code finish entry current (by omega) parsed
    have more : (cur.repeatBody x).pos < (cur.repeatBody x).len := by
      simp only [Suspended.repeatBody, Prefix.stop]
      omega
    rw [← bodyCost.unit]
    exact ⟨z, push.trans writes.control, loop.unread driver entry state more, live, flag⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
