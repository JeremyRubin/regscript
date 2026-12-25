import ExecJoinMeasure
import ExecJoinCharge
import ExecJoinLoop

/-! From the successful segment-reader return to the shared writer.
  Overlong or unfunded concatenations reject before any output copy.
  DigitsWrite.finish restores the caller on either writer result. -/
namespace RegScript.RV64.SailProof.BaseOp.Join

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w u t : Registers} {m a : RAM}
  {text : List Nat} {pc start writer fuel i n total : Nat} {work : Work}
  {x pre : Bytes} {xs : List Bytes}

theorem Code.prepareWrite (code : Code (loadLinked text 0) start)
    (write : DigitsWrite (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+487) w m)
    (live : Live domain v w pc m) (size : w 18 = x.length)
    (value : SourceOp.Borrow domain m (base v+16) x) :
    ∃ u, Write text domain s v u pc writer (start+517) m (base v+16) x := by
  have next := hit.then_tail image (by decide) (code.write rv w)
  have call := next.then_tail image (by decide) (Replay.direct_call write.call _)
  let u := put (output rv w) 1 (address (start+517))
  have held : Live domain v u pc m := by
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
  · change rv.plus (w 2) 16 = _
    rw [live.sp]; exact Nat.mod_eq_of_lt (by omega)
  change rv.plus (w 18) 0 = _
  rw [size]; exact Nat.mod_eq_of_lt (by omega)

def Prepared (text : List Nat) (domain : Nat → Prop) (v : Registers) (pc start writer : Nat)
    (m : RAM) (work : Work) (out : Bytes) (back : Cpu) :=
  ∃ u a, Outside v a (receipt v m (bodyCost work (VM.units out.length))) ∧
    Write text domain back v u pc writer (start+517) a (base v+16) out

theorem Code.run {back : Cpu} (code : Code (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start)
    (write : DigitsWrite (loadLinked text 0) start writer)
    (image : Link.Image text) (call : ByteCaller domain v u pc m)
    (result : Batch.CallResult text domain back u (start+83) a true)
    (same : ∀ i, base v+1584 ≤ i → i < v 2 → a i = m i)
    (mapped : Mapped domain 1648 (base v)) (data : PolicyOp.VerifyMachine domain v a work)
    (parts : Parts domain v a xs) :
    if 520 < xs.flatten.length ∨ work.remaining.toNat < VM.units xs.flatten.length then
      PolicyOp.Answer text domain back v pc a false
    else Link.ThroughMemory text domain (Prepared text domain v pc start writer a work xs.flatten)
      back := by
  have resume := code.resumeReader layout image call result same
  rw [if_pos (show true = true from rfl)] at resume
  obtain ⟨_, _, live, hit⟩ := resume
  have measured := code.measure layout image hit live mapped parts
  by_cases fits : xs.flatten.length ≤ 520
  · rw [if_pos fits] at measured
    obtain ⟨_, _, active, count, size, next⟩ := measured
    have charged := code.charge layout image next active data count size fits
    by_cases short : work.remaining.toNat < VM.units xs.flatten.length
    · rw [if_pos short] at charged
      rw [if_pos (Or.inr short)]
      exact charged
    rw [if_neg short] at charged
    rw [if_neg (show ¬(520 < xs.flatten.length ∨ work.remaining.toNat < VM.units xs.flatten.length) by omega)]
    obtain ⟨_, _, paid, num, total, go⟩ := charged
    refine (code.copyAll image go paid mapped data.above
      (parts.charged live.stack.top data.above _) num total fits).map ?_
    rintro back' ⟨_, z, _, held, length, keep, value, finish⟩
    obtain ⟨t, ready⟩ := code.prepareWrite write image finish held length value
    exact ⟨t, z, keep, ready⟩
  rw [if_neg fits] at measured
  rw [if_pos (Or.inl (Nat.lt_of_not_ge fits))]
  exact measured

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Join
