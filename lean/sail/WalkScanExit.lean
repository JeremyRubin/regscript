import WalkBaseCall
import WalkLoopScan

/-! Convert COMPLETE to WALK_MORE and pass other outcomes through. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure ScanExit (text : List Nat) (start : Nat) : Prop where
  image : Link.Image text
  resume : Resume (loadLinked text 0) start
  pop : Link.Epilogue (loadLinked text 0) (start+440) 112 slots
  outcome : ∀ op w, runSegment (loadLinked text 0) op 2 (start+437) w =
    let t := put w 11 (op.plus 0 1)
    if w 10 ≠ op.plus 0 1 then .tail (address (start+440)) t else .tail (address (start+439)) t

def Status (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc : Nat) (a : RAM) (n : Nat) :=
  ∃ cost t, Preserved v t ∧ t 10 = n ∧ Link.AtPC text domain s cost pc t a

def OperandStep (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc p len : Nat) (m : RAM) (result : Option Wire.Frame) :=
  ∃ a, Outside v a m ∧
    match result with
    | none => Invalid text domain s v pc a
    | some (.op _ rest) => More text domain s v pc a ∧ OperandReader (v 12) p len a rest
    | some .success => Status text domain s v pc a 2
    | _ => False

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {result : Option Wire.Frame}

theorem ScanExit.finish (code : ScanExit text start)
    (hit : Link.AtPC text domain s fuel (start+440) w a) (frame : Frame domain v pc w a) :
    Status text domain s v pc a (w 10) := by
  obtain ⟨t, abi, eq, path⟩ := frame.finish code.pop code.image hit (Restores.refl _)
    (fun _ _ _ => rfl)
  exact ⟨_, t, abi, eq, path⟩

theorem ScanExit.more (code : ScanExit text start)
    (hit : Link.AtPC text domain s fuel (start+439) w a) (frame : Frame domain v pc w a) :
    More text domain s v pc a :=
  code.finish (hit.then_tail code.image (by decide) (code.resume.more rv w))
    (frame.write 10 _ (by decide))

theorem ScanExit.packed (code : ScanExit text start)
    (hit : Link.AtPC text domain s fuel (start+437) w a) (frame : Frame domain v pc w a) :
    Status text domain s v pc a (stepStatus (w 10)) := by
  have test := code.outcome rv w
  dsimp only at test
  rw [show rv.plus 0 1 = 1 by rfl] at test
  unfold stepStatus
  split
  · rename_i one
    rw [if_neg (fun h => h one)] at test
    exact code.more (hit.then_tail code.image (by decide) test) (frame.write 11 1 (by decide))
  rename_i other
  rw [if_pos other] at test
  exact code.finish (w := put w 11 1) (hit.then_tail code.image (by decide) test) (frame.write 11 1 (by decide))

theorem ScanResult.step {n : Nat} (out : ScanResult v p len a n result)
    (away : Outside v a m)
    (exit_ : n = 0 ∨ n = 1 → Status text domain s v pc a (stepStatus n)) :
    OperandStep text domain s v pc p len m result := by
  refine ⟨a, away, ?_⟩
  cases result with
  | none =>
    change n = 0 at out
    subst n
    exact exit_ (.inl rfl)
  | some f =>
    cases f <;> simp only [ScanResult] at out
    obtain ⟨rfl, data⟩ := out
    exact ⟨exit_ (.inr rfl), data⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
