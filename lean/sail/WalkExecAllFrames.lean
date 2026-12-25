import WalkExecAllSteps
import WalkExecBranchResume
import WalkExecRepeatEnd
import WalkExecRepeatSlice

/-! Interpret a release scope as the walker's saved frames and active
  reader. Each cursor is relative to its activation's code origin. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Native.Execute

/-- A routine borrows the enclosing control frames and suspends the
    caller until the driver returns to the same depth. -/
inductive Activation where
  | main
  | routine (first : Nat) (f : Suspended) (fs : List Suspended) (frames : List Saved)
      (callerRAM : RAM)

def Activation.stack : Activation → List Suspended
  | .main => []
  | .routine _ f fs _ _ => f::fs

def Activation.frames : Activation → List Saved
  | .main => []
  | .routine _ _ _ frames _ => frames

def Activation.origin (a : Activation) (dir : ReleaseControl.Directory) : Nat :=
  match a with
  | .main => dir.starts.1
  | .routine first .. => first

def Scope.saved : Scope → Activation → List Saved
  | .root _ _, a => a.frames
  | .arm outer stop rest, a =>
    Conditional.continuation (stop+rest.length) stop :: outer.saved a
  | .visit outer start last body rest i, a =>
    ⟨start+body.length+rest.length, start+body.length, outer.ids.headD 0,
      body.length, last.toNat - i + 1⟩ :: outer.saved a

def Scope.reader (k : Scope) (a : Activation) (dir : ReleaseControl.Directory)
    (pos : Nat) (wire : Bytes) : Suspended :=
  ⟨a.origin dir, pos+wire.length, pos, (k.saved a).length, false⟩

theorem Scope.main (dir : ReleaseControl.Directory) :
    (Scope.root [] 0).reader .main dir 0 dir.main = mainReader dir := by
  simp [Scope.reader, Scope.saved, Activation.origin, Activation.frames, mainReader]

def Scope.aligned : Scope → Activation → Prop
  | .root ids depth, a =>
    Native.Execute.ifs a.frames = depth ∧ loops a.frames = ids.length ∧
      ∀ f ∈ a.stack, f.depth ≤ a.frames.length
  | .arm outer .., a | .visit outer .., a => outer.aligned a

theorem Scope.alignedMain : (Scope.root [] 0).aligned .main :=
  ⟨rfl, rfl, by simp [Activation.stack]⟩

theorem Scope.deep {k : Scope} {a : Activation} (root : k.aligned a) :
    ∀ f ∈ a.stack, f.depth ≤ (k.saved a).length := by
  induction k with
  | root ids depth => exact root.2.2
  | arm outer stop rest ih | visit outer _ _ _ _ _ ih =>
    exact fun f h => Nat.le_succ_of_le (ih root f h)

theorem Scope.depths {k : Scope} {a : Activation} (root : k.aligned a) :
    Native.Execute.ifs (k.saved a) = k.ifs ∧ loops (k.saved a) = k.ids.length := by
  induction k with
  | root ids depth => exact ⟨root.1, root.2.1⟩
  | arm outer stop rest ih =>
    simpa [Scope.ifs, Scope.ids, Scope.saved, Native.Execute.ifs, loops, List.countP_cons,
      Conditional.continuation] using ih root
  | visit outer start last body rest i ih =>
    simpa [Scope.ifs, Scope.ids, Scope.saved, Native.Execute.ifs, loops, List.countP_cons]
      using ih root

theorem Scope.exhausted (k : Scope) (a : Activation) (dir : ReleaseControl.Directory) (pos : Nat) (wire : Bytes) :
    k.reader a dir (pos+wire.length) [] = {k.reader a dir pos wire with pos := pos+wire.length} := rfl

theorem Scope.branch (k : Scope) (a : Activation) (dir : ReleaseControl.Directory) (pos : Nat) (sel : UInt8)
    {x : BranchPrefix} {bs : Bytes} (read : x.Read bs) (yes : Bool) :
    let cur := k.reader a dir pos (0x53::sel::bs)
    let start := pos+(1+1+Wire.compactWidth x.left+Wire.compactWidth x.right)
    let mid := start+(x.arm true).length
    let stop := mid+(x.arm false).length
    let arm := k.arm stop x.tail
    arm.saved a = branchFrame cur x :: k.saved a ∧
    arm.reader a dir (if yes then start else mid) (x.arm yes) = cur.branchArm x yes ∧
    arm.reader a dir (if yes then mid else stop) [] = cur.armEnd x yes ∧
    k.reader a dir stop x.tail = cur.branchTail x := by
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

theorem Scope.loop (k : Scope) (a : Activation) (dir : ReleaseControl.Directory) (pos i : Nat)
    {x : Prefix} {bs : Bytes} (read : readLoop bs = some x) :
    let cur := k.reader a dir pos (0x50::bs)
    let body := x.rest.take x.width.toNat
    let rest := x.rest.drop x.width.toNat
    let visit := k.visit (pos+3) x.last body rest i
    visit.saved a = repeatFrame cur x k.ids (x.last.toNat - i) :: k.saved a ∧
    visit.reader a dir (pos+3) body = cur.repeatBody x ∧
    visit.reader a dir (pos+3+body.length) [] = cur.bodyEnd x ∧
    k.reader a dir (pos+3+body.length) rest = cur.repeatTail x := by
  obtain ⟨rfl, fits⟩ := readLoop.some read
  simp [Scope.saved, Scope.reader, repeatFrame, Suspended.repeatBody, Suspended.repeatTail,
    Suspended.bodyEnd, Prefix.stop, Nat.min_eq_left fits]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
