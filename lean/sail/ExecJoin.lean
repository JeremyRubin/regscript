import ExecJoinMeasure
import ExecJoinCharge
import ExecJoinLoop

/-! From the successful segment-reader return to the shared writer.
  Overlong or unfunded concatenations reject before any output copy.
  The extension epilogue restores the caller on either writer result. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Join

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w u t : Registers} {m a : RAM}
  {text : List Nat} {pc start writer fuel i n total : Nat} {work : Work}
  {x pre : Bytes} {tag : UInt8} {byte segments : Nat} {xs : List Bytes}

structure Write (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v u : Registers)
    (pc writer start : Nat) (m : RAM) (xs : Bytes) : Prop extends Frame domain v u pc m where
  fits : ∀ i, u i < 2^64
  link : u 1 = address (start+451)
  arg : u 10 = v 10
  dst : u 11 = v 13
  ptr : u 12 = base v+192
  len : u 13 = xs.length
  value : SourceOp.Borrow domain m (base v+192) xs
  hit : ∃ n, Link.AtPC text domain s n writer u m

theorem Write.finish {back : Cpu} {ok : Bool}
    (write : Write text domain s v u pc writer start m x)
    (calls : Calls (loadLinked text 0) start byte segments writer)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (result : Batch.CallResult text domain back u (start+451) a ok)
    (same : ∀ i, u 2 ≤ i → i < v 2 → a i = m i) :
    PolicyOp.Answer text domain back v pc a ok := by
  obtain ⟨_, t, kept, status, hit⟩ := result
  have frame := write.keep kept (a := a) (fun i lo hi => same i (by rw [write.sp]; omega) hi)
  obtain ⟨_, saved, bit, done⟩ :=
    frame.finish layout image (hit.then_tail image (by decide) (calls.back rv _))
  exact ⟨_, _, saved, bit.trans status, done⟩

theorem Code.prepareWrite (code : Code (loadLinked text 0) start)
    (write : Calls (loadLinked text 0) start byte segments writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+445) w m)
    (live : Live domain v w pc m tag) (size : w 18 = x.length)
    (value : SourceOp.Borrow domain m (base v+192) x) :
    ∃ u, Write text domain s v u pc writer start m x := by
  have next := hit.then_tail image (by decide) (code.write rv w)
  have call := next.then_tail image (by decide) (Replay.direct_call write.writerCall _)
  let u := put (output rv w) 1 (address (start+451))
  have held : Live domain v u pc m tag := by
    unfold u output
    iterate 5 refine Live.set ?_ _ _ (by decide)
    exact live
  have := value.room
  refine ⟨u, held.toFrame, PolicyOp.Size.AtWord.fits call live.stack.fits ?_, rfl,
    ?_, ?_, ?_, ?_, value, _, call⟩
  · intro i other
    exact held.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)
  · change rv.plus (w 8) 0 = _
    rw [live.machine]; exact Nat.mod_eq_of_lt (live.stack.fits 10)
  · change rv.plus (w 9) 0 = _
    rw [live.dest]; exact Nat.mod_eq_of_lt (live.stack.fits 13)
  · change rv.plus (w 2) 192 = _
    rw [live.sp]; exact Nat.mod_eq_of_lt (by omega)
  change rv.plus (w 18) 0 = _
  rw [size]; exact Nat.mod_eq_of_lt (by omega)

def Prepared (text : List Nat) (domain : Nat → Prop) (v : Registers) (pc start writer : Nat)
    (m : RAM) (work : Work) (out : Bytes) (back : Cpu) :=
  ∃ u a, Outside v a (receipt v m (bodyCost work (VM.units out.length))) ∧
    Write text domain back v u pc writer start a out

theorem Code.run {back : Cpu} (code : Code (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start)
    (write : Calls (loadLinked text 0) start byte segments writer)
    (image : Link.Image text) (call : Caller domain v u pc m)
    (result : Batch.CallResult text domain back u (start+148) a true)
    (same : ∀ i, base v+3800 ≤ i → i < v 2 → a i = m i)
    (read : readLE a 1 (base v+17) = tag.toNat) (data : PolicyOp.VerifyMachine domain v a work)
    (parts : Parts domain v a xs) :
    if 520 < (combine tag xs).length ∨ work.remaining.toNat < VM.units (combine tag xs).length then
      PolicyOp.Answer text domain back v pc a false
    else Link.ThroughMemory text domain (Prepared text domain v pc start writer a work (combine tag xs))
      back := by
  have resume := code.resumeReader layout image call result same
  rw [if_pos (show true = true from rfl)] at resume
  obtain ⟨_, _, live, hit⟩ := resume
  have measured := code.measure layout image hit live read parts
  by_cases fits : (combine tag xs).length ≤ 520
  · rw [if_pos fits] at measured
    obtain ⟨_, _, active, count, size, next⟩ := measured
    have charged := code.charge layout image next active data count size fits
    by_cases short : work.remaining.toNat < VM.units (combine tag xs).length
    · rw [if_pos short] at charged
      rw [if_pos (Or.inr short)]
      exact charged
    rw [if_neg short] at charged
    rw [if_neg (show ¬(520 < (combine tag xs).length ∨ work.remaining.toNat < VM.units (combine tag xs).length) by omega)]
    obtain ⟨_, _, paid, num, total, go⟩ := charged
    refine (code.copyAll image go paid live.stack.mapped data.above
      (parts.charged live.stack.top data.above _) num total fits).map ?_
    rintro back' ⟨_, z, _, held, length, keep, value, finish⟩
    obtain ⟨t, ready⟩ := code.prepareWrite write image finish held length value
    exact ⟨t, z, keep, ready⟩
  rw [if_neg fits] at measured
  rw [if_pos (Or.inl (Nat.lt_of_not_ge fits))]
  exact measured

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Join
