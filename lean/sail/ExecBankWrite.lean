import ExecBankFrame
import ExecPolicySizeTail

/-! READ, POP, POPFRONT and COUNT all transfer their span to the
  value writer. Its Boolean result is returned without further tests. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {v w u : Registers} {s back : Cpu} {m r : RAM}
  {text : List Nat} {pc start writer fuel p : Nat} {xs : List UInt8} {ok : Bool}

structure WriteCode (code : List Insn) (start writer : Nat) : Prop where
  call : Replay.callTarget code (start+290) = some (address writer)
  resume : ∀ w, runSegment code rv 1 (start+292) w = .tail (address (start+72)) w

structure Write (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v u : Registers)
    (pc writer start : Nat) (m : RAM) (p : Nat) (xs : List UInt8) : Prop
    extends Frame domain v u pc m where
  link : u 1 = address (start+292)
  machine : u 10 = v 10
  dst : u 11 = v 13
  ptr : u 12 = p
  len : u 13 = xs.length
  value : SourceOp.Borrow domain m p xs
  hit : ∃ n, Link.AtPC text domain s n writer u m

theorem Write.fits (write : Write text domain s v u pc writer start m p xs) :
    ∀ i, u i < 2^64 := by
  obtain ⟨_, hit⟩ := write.hit
  apply PolicyOp.Size.AtWord.fits hit write.stack.fits
  intro i other
  exact write.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)

theorem WriteCode.prepare (code : WriteCode (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+290) w m)
    (frame : Frame domain v w pc m) (machine : w 10 = v 10) (dst : w 11 = v 13)
    (source : w 12 = p) (size : w 13 = xs.length) (value : SourceOp.Borrow domain m p xs) :
    ∃ u, Write text domain s v u pc writer start m p xs := by
  have call := hit.then_tail image (by decide) (Replay.direct_call code.call _)
  exact ⟨_, frame.put 1 (address (start+292)) (by decide), rfl, machine, dst, source, size, value, _, call⟩

theorem WriteCode.finish (code : WriteCode (loadLinked text 0) start writer)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (write : Write text domain s v u pc writer start m p xs)
    (result : Batch.CallResult text domain back u (start+292) r ok)
    (same : ∀ i, u 2 ≤ i → i < v 2 → r i = m i) :
    PolicyOp.Answer text domain back v pc r ok := by
  obtain ⟨_, t, held, status, hit⟩ := result
  have frame := write.toFrame.keep held (a := r) (fun i lo hi => same i (by rw [write.sp]; omega) hi)
  exact frame.answer layout image (hit.then_tail image (by decide) (code.resume t)) status

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
