import ExecBaseByte
import ExecPolicySizeTail

/-! DIGITS passes the result array to the shared base writer.
  Both writer outcomes return through the base epilogue. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w u : Registers} {s back : Cpu} {m r : RAM}
  {text : List Nat} {pc start writer fuel p : Nat} {xs : List UInt8} {ok : Bool}

structure DigitsWrite (code : List Insn) (start writer : Nat) : Prop where
  digits : ∀ op w, runSegment code op 1 (start+732) w =
    .tail (address (start+733)) (put w 12 (op.plus (w 2) 528))
  args : ∀ op w, runSegment code op 2 (start+733) w =
    .tail (address (start+735)) (put (put w 10 (op.plus (w 8) 0)) 11 (op.plus (w 9) 0))
  call : Replay.callTarget code (start+735) = some (address writer)
  back : ∀ op w, runSegment code op 1 (start+737) w = .tail (address (start+739)) w

structure Write (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v u : Registers)
    (pc writer ret : Nat) (m : RAM) (p : Nat) (xs : List UInt8) : Prop
    extends Frame domain v u pc m where
  fits : ∀ i, u i < 2^64
  link : u 1 = address ret
  arg : u 10 = v 10
  dst : u 11 = v 13
  ptr : u 12 = p
  len : u 13 = xs.length
  value : SourceOp.Borrow domain m p xs
  hit : ∃ n, Link.AtPC text domain s n writer u m
  back : ∀ op w, runSegment (loadLinked text 0) op 1 ret w = .tail (address (ret+2)) w

theorem DigitsWrite.prepare (code : DigitsWrite (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+733) w m)
    (active : Writer domain v w pc m) (source : w 12 = p) (size : w 13 = xs.length)
    (value : SourceOp.Borrow domain m p xs) :
    ∃ u, Write text domain s v u pc writer (start+737) m p xs := by
  have args := hit.then_tail image (by decide) (code.args rv w)
  have call := args.then_tail image (by decide) (Replay.direct_call code.call _)
  have machine : rv.plus (w 8) 0 = v 10 := by
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits 10)
  have dest : rv.plus (w 9) 0 = v 13 := by
    rw [active.dest]
    exact Nat.mod_eq_of_lt (active.stack.fits 13)
  have held := ((active.toFrame.put 10 (rv.plus (w 8) 0) (by decide)).put 11
    (rv.plus (w 9) 0) (by decide)).put 1 (address (start+737)) (by decide)
  refine ⟨_, held, PolicyOp.Size.AtWord.fits call active.stack.fits ?_, rfl,
    machine, dest, source, size, value, ⟨_, call⟩, code.back⟩
  intro i other
  exact held.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)

theorem DigitsWrite.run (code : DigitsWrite (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+732) w m)
    (active : ByteCaller domain v w pc m) (size : w 13 = xs.length)
    (value : SourceOp.Borrow domain m (base v+528) xs) :
    ∃ u, Write text domain s v u pc writer (start+737) m (base v+528) xs := by
  have := value.room
  have ptr : rv.plus (w 2) 528 = base v+528 := by
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  exact code.prepare image (hit.then_tail image (by decide) (code.digits rv w))
    ⟨active.toFrame.put 12 _ (by decide), active.machine, active.dest⟩ ptr size value

theorem Write.finish
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (write : Write text domain s v u pc writer (start+737) m p xs)
    (result : Batch.CallResult text domain back u (start+737) r ok)
    (same : ∀ i, u 2 ≤ i → i < v 2 → r i = m i) :
    PolicyOp.Answer text domain back v pc r ok := by
  obtain ⟨_, t, kept, status, hit⟩ := result
  have frame := write.toFrame.keep kept (a := r) (fun i lo hi => same i (by rw [write.sp]; omega) hi)
  obtain ⟨_, saved, bit, done⟩ :=
    frame.finish layout image (hit.then_tail image (by decide) (write.back rv t))
  exact ⟨_, _, saved, bit.trans status, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
