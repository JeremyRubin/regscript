import WalkExecRepeatSlice
import WalkExecReservedList

/-! Run the dispatch, operand reads, body charge and push of REPEAT.
  Failure reaches the deque cleanup. Success reenters walk_step at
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

theorem AtWalk.paid {b : UInt8}
    (walk : AtWalk text domain s v caller pc m site start owner program count addr bytes
      work calls cur fs)
    (headers : Headers text bytes addr start) (entry : DequeCaller domain v caller pc)
    (data : LiveFrames v m cur frames ids)
    (head : cur.rest program = b::bs) (normal : Pending (poolBase v) b)
    (funded : work.remaining.toNat ≠ 0) :
    ∃ w a, Instruction text domain s v w caller pc a site start owner program count addr bytes
      (Batch.unitCost work) (calls+1) (cur.afterId program) fs b bs ∧
      ControlWrites v a m ∧ LiveFrames v a (cur.afterId program) frames ids := by
  obtain ⟨_, w, step, _, _⟩ := walk.instruction headers entry head normal funded
  let a := Batch.update w (consumed w cur.len b bs m) (Batch.unitCost work) (calls+1)
  have header := (step.call.consume step.args entry walk.2.driver head).1
  have paid (k : Nat) (scratch : k < v 2-256 ∨ v 2 ≤ k)
      (cursor : k < v 2+10104 ∨ v 2+10112 ≤ k)
      (fee : k < v 10+16 ∨ v 10+28 ≤ k) : a k = m k :=
    (Batch.update_outside _ _ _ _ k (by rw [step.call.machine]; exact fee)).trans
      (header k scratch cursor)
  have first : ReadStep v a m := fun k sp => paid k (by omega)
  have writes : ControlWrites v a m := fun k sp fields fee _ => paid k sp (by omega) fee
  have current := data.read (f := cur.afterId program) entry first rfl
  exact ⟨w, a, step, writes, current⟩

theorem AtWalk.repeatStart
    (walk : AtWalk text domain s v caller pc m site start owner program count addr bytes
      work calls cur fs)
    (headers : Headers text bytes addr start) (code : LoopStep text start reader)
    (driver : DriverCode text site start l) (finish : ExecFinish text site start)
    (entry : DequeCaller domain v caller pc) (data : LiveFrames v m cur frames ids)
    (head : cur.rest program = 0x50::bs) :
    if work.remaining.toNat = 0 ∨ 4 ≤ ids.length then
      ∃ a, ThroughFree text domain s v caller pc a site owner false
    else match readLoop bs with
      | none => ∃ a, ThroughFree text domain s v caller pc a site owner false
      | some x =>
        if x.width.toNat = 0 ∨ work.remaining.toNat-1 < VM.units x.width.toNat then
          ∃ a, ThroughFree text domain s v caller pc a site owner false
        else
          ∃ a, ControlWrites v a m ∧
            AtWalk text domain s v caller pc a site start owner program count addr bytes
              (bodyCost work (VM.units x.width.toNat+1)) (calls+1) (cur.repeatBody x) fs ∧
            LiveFrames v a (cur.repeatBody x) (x.enter cur.len frames ids).frames (0::ids) ∧
            readLE a 1 (v 10+73) = 1 := by
  by_cases empty : work.remaining.toNat = 0
  · have size := walk.2.driver.unread
    rw [head, List.length_cons] at size
    rw [if_pos (.inl empty)]
    exact walk.depleted finish headers.cost entry (by omega) empty
  obtain ⟨w, a, step, writes, current⟩ :=
    walk.paid headers entry data head (repeat_pending _) empty
  have parsed := step.repeatRead code finish entry current.shared (Suspended.rest_after head)
  dsimp only at parsed
  by_cases full : 4 ≤ ids.length
  · rw [if_pos (.inr full)]
    rw [if_pos full] at parsed
    exact ⟨_, parsed⟩
  rw [if_neg (not_or.mpr ⟨empty, full⟩)]
  rw [if_neg full] at parsed
  cases read : readLoop bs with
  | none =>
    rw [read] at parsed
    exact ⟨_, parsed⟩
  | some x =>
    rw [read] at parsed
    dsimp only at parsed ⊢
    rw [unit_remaining empty] at parsed
    split
    · rename_i reject
      rw [if_pos reject] at parsed
      exact ⟨_, parsed⟩
    rename_i ok
    rw [if_neg ok] at parsed
    obtain ⟨z, push, loop, state, live, flag⟩ :=
      step.repeatEnter code finish entry current (by omega) parsed
    have more : (cur.repeatBody x).pos < (cur.repeatBody x).len := by
      simp only [Suspended.repeatBody, Prefix.stop]
      omega
    rw [← bodyCost.unit]
    exact ⟨z, push.trans writes, loop.unread driver entry state more, live, flag⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
