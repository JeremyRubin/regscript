import WalkExecAllSteps
import WalkExecBranchResume
import WalkExecRepeatEnd
import WalkExecRepeatSlice

/-! Interpret a release scope as the walker's saved frames and active
  reader. All cursor positions are relative to the same main body. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Native.Execute

def Scope.saved : Scope → List Saved
  | .root _ _ => []
  | .arm outer stop rest =>
    Conditional.continuation (stop+rest.length) stop :: outer.saved
  | .visit outer start last body rest i =>
    ⟨start+body.length+rest.length, start+body.length, outer.ids.headD 0,
      body.length, last.toNat - i + 1⟩ :: outer.saved

def Scope.reader (k : Scope) (dir : ReleaseControl.Directory) (pos : Nat) (wire : Bytes) : Suspended :=
  ⟨dir.starts.1, pos+wire.length, pos, k.saved.length, false⟩

theorem Scope.main (dir : ReleaseControl.Directory) :
    (Scope.root [] 0).reader dir 0 dir.main = mainReader dir := by
  simp [Scope.reader, Scope.saved, mainReader]

/-- Standalone main starts with no caller ordinals or enclosing IF. -/
def Scope.inMain : Scope → Prop
  | .root ids depth => ids = [] ∧ depth = 0
  | .arm outer .. | .visit outer .. => outer.inMain

theorem Scope.depths {k : Scope} (root : k.inMain) :
    Native.Execute.ifs k.saved = k.ifs ∧ loops k.saved = k.ids.length := by
  induction k with
  | root ids depth =>
    obtain ⟨rfl, rfl⟩ : ids = [] ∧ depth = 0 := root
    exact ⟨rfl, rfl⟩
  | arm outer stop rest ih =>
    simpa [Scope.ifs, Scope.ids, Scope.saved, Native.Execute.ifs, loops, List.countP_cons,
      Conditional.continuation] using ih root
  | visit outer start last body rest i ih =>
    simpa [Scope.ifs, Scope.ids, Scope.saved, Native.Execute.ifs, loops, List.countP_cons]
      using ih root

theorem Scope.exhausted (k : Scope) (dir : ReleaseControl.Directory) (pos : Nat) (wire : Bytes) :
    k.reader dir (pos+wire.length) [] = {k.reader dir pos wire with pos := pos+wire.length} := rfl

theorem Scope.branch (k : Scope) (dir : ReleaseControl.Directory) (pos : Nat) (sel : UInt8)
    {x : BranchPrefix} {bs : Bytes} (read : x.Read bs) (yes : Bool) :
    let cur := k.reader dir pos (0x53::sel::bs)
    let start := pos+(1+1+Wire.compactWidth x.left+Wire.compactWidth x.right)
    let mid := start+(x.arm true).length
    let stop := mid+(x.arm false).length
    let arm := k.arm stop x.tail
    arm.saved = branchFrame cur x :: k.saved ∧
    arm.reader dir (if yes then start else mid) (x.arm yes) = cur.branchArm x yes ∧
    arm.reader dir (if yes then mid else stop) [] = cur.armEnd x yes ∧
    k.reader dir stop x.tail = cur.branchTail x := by
  obtain ⟨rest, left, right⟩ := read.sizes
  obtain ⟨p, n, eq⟩ := Wire.compact_prefix _ _ _ left
  obtain ⟨q, m, eq'⟩ := Wire.compact_prefix _ _ _ right
  have size : bs.length = Wire.compactWidth x.left+Wire.compactWidth x.right+x.body.length := by
    rw [eq, eq', List.length_append, List.length_append, n, m, Nat.add_assoc]
  have := read.valid
  cases yes <;>
    simp [Scope.saved, Scope.reader, branchFrame, Suspended.armEnd, Suspended.branchArm,
      Suspended.branchTail, BranchPrefix.stop, BranchPrefix.splitPC, BranchPrefix.first,
      BranchPrefix.arm, BranchPrefix.tail, Conditional.continuation] <;> omega

theorem Scope.loop (k : Scope) (dir : ReleaseControl.Directory) (pos i : Nat)
    {x : Prefix} {bs : Bytes} (read : readLoop bs = some x) :
    let cur := k.reader dir pos (0x50::bs)
    let body := x.rest.take x.width.toNat
    let rest := x.rest.drop x.width.toNat
    let visit := k.visit (pos+3) x.last body rest i
    visit.saved = repeatFrame cur x k.ids (x.last.toNat - i) :: k.saved ∧
    visit.reader dir (pos+3) body = cur.repeatBody x ∧
    visit.reader dir (pos+3+body.length) [] = cur.bodyEnd x ∧
    k.reader dir (pos+3+body.length) rest = cur.repeatTail x := by
  obtain ⟨rfl, fits⟩ := readLoop.some read
  simp [Scope.saved, Scope.reader, repeatFrame, Suspended.repeatBody, Suspended.repeatTail,
    Suspended.bodyEnd, Prefix.stop, Nat.min_eq_left fits]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
