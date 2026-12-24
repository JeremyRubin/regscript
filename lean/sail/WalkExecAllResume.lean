import WalkExecAllFrames
import WalkExecBranchRun

/-! The linked walker resumes from the saved bounds. An exhausted
  child need not retain the header bytes used to enter it. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge ReleaseBatch Native.Execute

variable {text bytes : List Nat} {domain : Nat → Prop} {v caller : Registers}
  {s : Cpu} {pc site start owner count addr policy take reader : Nat} {l : Site}
  {program body rest : Bytes} {dir : ReleaseControl.Directory}
  {pos stop i : Nat} {last : UInt8} {m : RAM} {work : Work} {calls : UInt32}

theorem Scope.join (k : Scope)
    (walk : AtRange text domain s v caller pc site start owner program count addr bytes
      ((k.arm stop rest).reader dir pos []) [] (k.arm stop rest).saved
      (k.arm stop rest).ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (entry : DequeCaller domain v caller pc) (le : pos ≤ stop)
    (valid : (k.reader dir stop rest).valid program) :
    ∃ a, ControlWrites v a m ∧
      AtRange text domain s v caller pc site start owner program count addr bytes
        (k.reader dir stop rest) [] k.saved k.ids a work calls ∧
      (Inactive v m k.ids → Inactive v a k.ids) := by
  -- Only the split and join positions enter the pop. Use the whole
  -- program as the length witness so the synthetic range starts at zero.
  let cur := k.reader dir stop rest
  let x : BranchPrefix := ⟨pos, stop-pos, program⟩
  have split : x.splitPC cur.len = pos := by
    have whole : cur.len ≤ program.length := Nat.le_trans (Nat.le_add_left _ _) valid.2
    simp [BranchPrefix.splitPC, BranchPrefix.first, x, Nat.sub_eq_zero_of_le whole]
  have endPos : x.stop cur.len = stop := by
    rw [BranchPrefix.stop, split]
    exact Nat.add_sub_of_le le
  have done : (k.arm stop rest).reader dir pos [] = cur.armEnd x true := by
    simp only [Suspended.armEnd, Suspended.branchArm, ↓reduceIte, split]
    rfl
  have saved : (k.arm stop rest).saved = branchFrame cur x :: k.saved := by
    rw [branchFrame, endPos]
    rfl
  have tail : k.reader dir stop rest = cur.branchTail x := by
    rw [Suspended.branchTail, endPos]
    rfl
  rw [done, saved] at walk
  rw [tail] at valid ⊢
  exact AtRange.branchEnd (cur := cur) (x := x) (yes := true) walk code entry (by simp) valid

private theorem Scope.repeatShape (k : Scope) (dir : ReleaseControl.Directory)
    (pos : Nat) (last : UInt8) (rest : Bytes) (small : body.length < 256) :
    ∃ (cur : Suspended) (x : Prefix),
      x.width.toNat = body.length ∧
      (∀ i, (k.visit pos last body rest i).saved =
        repeatFrame cur x k.ids (last.toNat - i) :: k.saved) ∧
      (∀ i, (k.visit pos last body rest i).reader dir (pos+body.length) [] = cur.bodyEnd x) ∧
      (∀ i, (k.visit pos last body rest i).reader dir pos body = cur.repeatBody x) ∧
      k.reader dir (pos+body.length) rest = cur.repeatTail x := by
  refine ⟨k.reader dir (pos+body.length) rest, ⟨last, body.length.toUInt8, body++rest⟩, ?_⟩
  have width : body.length.toUInt8.toNat = body.length := UInt8.toNat_ofNat_of_lt' small
  simp [Scope.reader, Scope.saved, repeatFrame, Suspended.bodyEnd, Suspended.repeatBody,
    Suspended.repeatTail, Prefix.stop, width, Nat.add_assoc]

theorem Scope.rewind (k : Scope)
    (walk : AtRange text domain s v caller pc site start owner program count addr bytes
      ((k.visit pos last body rest i).reader dir (pos+body.length) []) []
      (k.visit pos last body rest i).saved (k.visit pos last body rest i).ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (entry : DequeCaller domain v caller pc) (positive : 0 < body.length)
    (small : body.length < 256) (more : i < last.toNat) :
    ∃ a, ControlWrites v a m ∧
      AtRange text domain s v caller pc site start owner program count addr bytes
        ((k.visit pos last body rest (i+1)).reader dir pos body) []
        (k.visit pos last body rest (i+1)).saved (k.visit pos last body rest (i+1)).ids a work calls ∧
      Inactive v a (k.visit pos last body rest (i+1)).ids := by
  obtain ⟨cur, x, width, saved, done, again, _⟩ := k.repeatShape dir pos last rest small
  have bound := last.toNat_lt
  have ord : i.toUInt8.toNat = i := UInt8.toNat_ofNat_of_lt' (Nat.lt_trans more bound)
  have next : (i.toUInt8+1).toNat = i+1 := by
    rw [UInt8.toNat_add, UInt8.toNat_one, ord, Nat.mod_eq_of_lt (by omega)]
  rw [done, saved, Scope.ids, show last.toNat - i = last.toNat - (i+1) + 1 by omega] at walk
  have data := walk.2
  rw [← ord] at data
  obtain ⟨a, same, resumed, frames⟩ := walk.1.repeatRewind (cur := cur) (x := x)
    (ord := i.toUInt8) code.resume code.driver entry data (by omega)
  rw [next, ord] at frames
  rw [again, saved]
  exact ⟨a, same, ⟨resumed, frames⟩, .cons _ _ _ _⟩

theorem Scope.leave (k : Scope)
    (walk : AtRange text domain s v caller pc site start owner program count addr bytes
      ((k.visit pos last body rest last.toNat).reader dir (pos+body.length) []) []
      (k.visit pos last body rest last.toNat).saved
      (k.visit pos last body rest last.toNat).ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (entry : DequeCaller domain v caller pc) (small : body.length < 256)
    (valid : (k.reader dir (pos+body.length) rest).valid program) :
    ∃ a, ControlWrites v a m ∧
      AtRange text domain s v caller pc site start owner program count addr bytes
        (k.reader dir (pos+body.length) rest) [] k.saved k.ids a work calls ∧
      Inactive v a k.ids := by
  obtain ⟨cur, x, _, saved, done, _, tail⟩ := k.repeatShape dir pos last rest small
  rw [done, saved, Nat.sub_self, Scope.ids] at walk
  rw [tail] at valid ⊢
  obtain ⟨a, same, loop, state, data, idle⟩ := walk.1.repeatLeave (cur := cur) (x := x)
    (ord := last) code.resume code.driver entry walk.2 valid
  exact ⟨a, same, ⟨loop.nested code.driver entry state (by simp), data⟩, idle (.cons _ _ _ _)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
