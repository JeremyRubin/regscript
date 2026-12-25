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
  {pos stop i : Nat} {last : UInt8} {a : Activation} {m : RAM} {work : Work} {calls : UInt32}

theorem Scope.join (k : Scope)
    (walk : AtCursor text domain s v caller pc site start owner program count addr bytes
      ((k.arm stop rest).reader a dir pos []) a.stack ((k.arm stop rest).saved a)
      (k.arm stop rest).ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (entry : DequeCaller domain v caller pc) (root : k.aligned a)
    (le : pos ≤ stop)
    (valid : (k.reader a dir stop rest).valid program) :
    ∃ z, ControlWrites v z m ∧
      AtCursor text domain s v caller pc site start owner program count addr bytes
        (k.reader a dir stop rest) a.stack (k.saved a) k.ids z work calls ∧
      (Inactive v m k.ids → Inactive v z k.ids) := by
  -- Only the split and join positions enter the pop. Use the whole
  -- program as the length witness so the synthetic range starts at zero.
  let cur := k.reader a dir stop rest
  let x : BranchPrefix := ⟨pos, stop-pos, program⟩
  have split : x.splitPC cur.len = pos := by
    have whole : cur.len ≤ program.length := Nat.le_trans (Nat.le_add_left _ _) valid.2
    simp [BranchPrefix.splitPC, BranchPrefix.first, x, Nat.sub_eq_zero_of_le whole]
  have endPos : x.stop cur.len = stop := by
    rw [BranchPrefix.stop, split]
    exact Nat.add_sub_of_le le
  have done : (k.arm stop rest).reader a dir pos [] = cur.armEnd x true := by
    simp only [Suspended.armEnd, Suspended.branchArm, ↓reduceIte, split]
    rfl
  have saved : (k.arm stop rest).saved a = branchFrame cur x :: k.saved a := by
    rw [branchFrame, endPos]
    rfl
  have tail : k.reader a dir stop rest = cur.branchTail x := by
    rw [Suspended.branchTail, endPos]
    rfl
  rw [done, saved] at walk
  rw [tail] at valid ⊢
  exact AtCursor.branchEnd (cur := cur) (x := x) (yes := true) walk code entry (Scope.deep root) valid

private theorem Scope.repeatShape (k : Scope) (a : Activation) (dir : ReleaseControl.Directory)
    (pos : Nat) (last : UInt8) (rest : Bytes) (small : body.length < 256) :
    ∃ (cur : Suspended) (x : Prefix),
      x.width.toNat = body.length ∧
      (∀ i, (k.visit pos last body rest i).saved a =
        repeatFrame cur x k.ids (last.toNat - i) :: k.saved a) ∧
      (∀ i, (k.visit pos last body rest i).reader a dir (pos+body.length) [] = cur.bodyEnd x) ∧
      (∀ i, (k.visit pos last body rest i).reader a dir pos body = cur.repeatBody x) ∧
      k.reader a dir (pos+body.length) rest = cur.repeatTail x := by
  refine ⟨k.reader a dir (pos+body.length) rest, ⟨last, body.length.toUInt8, body++rest⟩, ?_⟩
  have width : body.length.toUInt8.toNat = body.length := UInt8.toNat_ofNat_of_lt' small
  simp [Scope.reader, Scope.saved, repeatFrame, Suspended.bodyEnd, Suspended.repeatBody,
    Suspended.repeatTail, Prefix.stop, width, Nat.add_assoc]

theorem Scope.rewind (k : Scope)
    (walk : AtCursor text domain s v caller pc site start owner program count addr bytes
      ((k.visit pos last body rest i).reader a dir (pos+body.length) []) a.stack
      ((k.visit pos last body rest i).saved a) (k.visit pos last body rest i).ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (entry : DequeCaller domain v caller pc) (root : k.aligned a)
    (positive : 0 < body.length)
    (small : body.length < 256) (more : i < last.toNat) :
    ∃ z, ControlWrites v z m ∧
      AtCursor text domain s v caller pc site start owner program count addr bytes
        ((k.visit pos last body rest (i+1)).reader a dir pos body) a.stack
        ((k.visit pos last body rest (i+1)).saved a) (k.visit pos last body rest (i+1)).ids z work calls ∧
      Inactive v z (k.visit pos last body rest (i+1)).ids := by
  obtain ⟨cur, x, width, saved, done, again, tail⟩ := k.repeatShape a dir pos last rest small
  have bound := last.toNat_lt
  have ord : i.toUInt8.toNat = i := UInt8.toNat_ofNat_of_lt' (Nat.lt_trans more bound)
  have next : (i.toUInt8+1).toNat = i+1 := by
    rw [UInt8.toNat_add, UInt8.toNat_one, ord, Nat.mod_eq_of_lt (by omega)]
  rw [done, saved, Scope.ids, show last.toNat - i = last.toNat - (i+1) + 1 by omega] at walk
  have depth : (k.saved a).length = cur.depth := congrArg Suspended.depth tail
  have deeper (f : Suspended) (h : f ∈ a.stack) : f.depth < cur.depth+1 := by
    rw [← depth]; exact Nat.lt_succ_of_le (Scope.deep root f h)
  have active := walk.deeper deeper
  have data := walk.2
  rw [← ord] at data
  obtain ⟨z, same, resumed, frames⟩ := active.1.repeatRewind (cur := cur) (x := x)
    (ord := i.toUInt8) code.resume code.driver entry data (by omega)
  rw [next, ord] at frames
  rw [again, saved]
  exact ⟨z, same, AtRange.cursorDeeper ⟨resumed, frames⟩ deeper, .cons _ _ _ _⟩

theorem Scope.leave (k : Scope)
    (walk : AtCursor text domain s v caller pc site start owner program count addr bytes
      ((k.visit pos last body rest last.toNat).reader a dir (pos+body.length) []) a.stack
      ((k.visit pos last body rest last.toNat).saved a)
      (k.visit pos last body rest last.toNat).ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (entry : DequeCaller domain v caller pc) (root : k.aligned a)
    (small : body.length < 256)
    (valid : (k.reader a dir (pos+body.length) rest).valid program) :
    ∃ z, ControlWrites v z m ∧
      AtCursor text domain s v caller pc site start owner program count addr bytes
        (k.reader a dir (pos+body.length) rest) a.stack (k.saved a) k.ids z work calls ∧
      Inactive v z k.ids := by
  obtain ⟨cur, x, _, saved, done, _, tail⟩ := k.repeatShape a dir pos last rest small
  rw [done, saved, Nat.sub_self, Scope.ids] at walk
  rw [tail] at valid ⊢
  have depth : (k.saved a).length = cur.depth := congrArg Suspended.depth tail
  have deep := Scope.deep root
  rw [depth] at deep
  exact walk.repeatLeave (cur := cur) (x := x) (ord := last) code entry deep valid

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
