import ExecHashFrame
import ExecPolicySizeTail

/-! PATH and CHAIN pass their final span to the same writer as HASH.
  The writer's Boolean result flows through the unconditional jump
  at +252 and the common hash epilogue. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {v w u : Registers} {s back : Cpu} {m r : RAM}
  {text : List Nat} {pc start writer fuel p ret : Nat} {xs : List UInt8} {ok : Bool}

structure WriteCode (code : List Insn) (start : Nat) : Prop where
  args : ∀ op w, runSegment code op 4 (start+333) w =
    let t := put (put w 10 (op.plus (w 9) 0)) 11 (op.plus (w 8) 0)
    .tail (address (start+250)) (put t 13 (op.plus (w 18) 0))
  resume : ∀ w, runSegment code rv 1 (start+252) w = .tail (address (start+288)) w

structure Write (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v u : Registers)
    (pc writer ret : Nat) (m : RAM) (p : Nat) (xs : List UInt8) : Prop
    extends Frame domain v u pc m where
  link : u 1 = address ret
  machine : u 10 = v 10
  dst : u 11 = v 13
  ptr : u 12 = p
  len : u 13 = xs.length
  value : SourceOp.Borrow domain m p xs
  hit : ∃ n, Link.AtPC text domain s n writer u m

theorem Write.fits (write : Write text domain s v u pc writer ret m p xs) :
    ∀ i, u i < 2^64 := by
  obtain ⟨_, hit⟩ := write.hit
  apply PolicyOp.Size.AtWord.fits hit write.stack.fits
  intro i other
  exact write.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)

theorem WriteCode.prepare (code : WriteCode (loadLinked text 0) start)
    (target : Replay.callTarget (loadLinked text 0) (start+250) = some (address writer))
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+333) w m)
    (frame : Frame domain v w pc m) (machine : w 9 = v 10) (dst : w 8 = v 13)
    (source : w 12 = p) (size : w 18 = xs.length) (value : SourceOp.Borrow domain m p xs) :
    ∃ u, Write text domain s v u pc writer (start+252) m p xs := by
  have args := hit.then_tail image (by decide) (code.args rv w)
  have call := args.then_tail image (by decide) (Replay.direct_call target _)
  have := value.room
  refine ⟨_, ?_, rfl, ?_, ?_, ?_, ?_, value, _, call⟩
  · iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact frame
  · exact (congrArg (rv.plus · 0) machine).trans (Nat.mod_eq_of_lt (frame.stack.fits 10))
  · exact (congrArg (rv.plus · 0) dst).trans (Nat.mod_eq_of_lt (frame.stack.fits 13))
  · exact source
  exact (congrArg (rv.plus · 0) size).trans (Nat.mod_eq_of_lt (by omega))

theorem WriteCode.finish (code : WriteCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (write : Write text domain s v u pc writer (start+252) m p xs)
    (result : Batch.CallResult text domain back u (start+252) r ok)
    (same : ∀ i, u 2 ≤ i → i < v 2 → r i = m i) :
    PolicyOp.Answer text domain back v pc r ok := by
  obtain ⟨_, t, held, status, hit⟩ := result
  have frame := write.toFrame.keep held (a := r) (fun i lo hi => same i (by rw [write.sp]; omega) hi)
  exact frame.answer layout image (hit.then_tail image (by decide) (code.resume t)) status

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
