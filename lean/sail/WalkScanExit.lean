import WalkBaseCall
import WalkLoopScan

/-! The ordinary base path branches on a boolean. The packed path
  compares an Outcome with COMPLETE and can propagate a marker. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure ScanExit (text : List Nat) (start : Nat) : Prop where
  image : Link.Image text
  resume : Resume (loadLinked text 0) start
  pop : Link.Epilogue (loadLinked text 0) (start+161) 80 slots
  test : ∀ w, runSegment (loadLinked text 0) rv 1 (start+196) w =
    if w 10 ≠ 0 then .tail (address (start+160)) w else .tail (address (start+197)) w
  zero : ∀ w, runSegment (loadLinked text 0) rv 1 (start+197) w = .tail (address (start+161)) w
  outcome : ∀ op w, runSegment (loadLinked text 0) op 2 (start+545) w =
    let t := put w 11 (op.plus 0 1)
    if w 10 = op.plus 0 1 then .tail (address (start+160)) t else .tail (address (start+547)) t
  stop : ∀ w, runSegment (loadLinked text 0) rv 1 (start+547) w = .tail (address (start+161)) w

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
    (hit : Link.AtPC text domain s fuel (start+161) w a) (frame : Frame domain v pc w a) :
    Status text domain s v pc a (w 10) := by
  obtain ⟨t, abi, eq, path⟩ := frame.finish code.pop code.image hit (Restores.refl _)
    (fun _ _ _ => rfl)
  exact ⟨_, t, abi, eq, path⟩

theorem ScanExit.more (code : ScanExit text start)
    (hit : Link.AtPC text domain s fuel (start+160) w a) (frame : Frame domain v pc w a) :
    More text domain s v pc a :=
  code.finish (hit.then_tail code.image (by decide) (code.resume.more rv w))
    (frame.write 10 _ (by decide))

theorem ScanExit.packed (code : ScanExit text start)
    (hit : Link.AtPC text domain s fuel (start+545) w a) (frame : Frame domain v pc w a) :
    Status text domain s v pc a (stepStatus (w 10)) := by
  have test := code.outcome rv w
  dsimp only at test
  rw [show rv.plus 0 1 = 1 by rfl] at test
  unfold stepStatus
  split
  · rename_i one
    rw [if_pos one] at test
    exact code.more (hit.then_tail code.image (by decide) test) (frame.write 11 1 (by decide))
  rename_i other
  rw [if_neg other] at test
  have next := hit.then_tail code.image (by decide) test
  exact code.finish (w := put w 11 1) (next.then_tail code.image (by decide) (code.stop _))
    (frame.write 11 1 (by decide))

theorem ScanExit.ordinary (code : ScanExit text start)
    (hit : Link.AtPC text domain s fuel (start+196) w a) (frame : Frame domain v pc w a)
    (boolean : w 10 = 0 ∨ w 10 = 1) :
    Status text domain s v pc a (stepStatus (w 10)) := by
  have test := code.test w
  rcases boolean with zero | one
  · rw [if_neg (fun ne => ne zero)] at test
    have next := hit.then_tail code.image (by decide) test
    rw [stepStatus, if_neg (by omega)]
    exact code.finish (next.then_tail code.image (by decide) (code.zero _)) frame
  rw [if_pos (by omega)] at test
  rw [stepStatus, if_pos one]
  exact code.more (hit.then_tail code.image (by decide) test) frame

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
