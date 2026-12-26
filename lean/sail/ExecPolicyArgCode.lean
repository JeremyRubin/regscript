import PolicyConstCode

/-! ARG selects the witness reader before joining CONST's width,
  fee and payload code. The original program reader remains intact. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arg

noncomputable section

open Verifier

structure Code (text : List Nat) (policy compact take : Nat) : Prop where
  common : Const.Code (loadLinked text 0) policy compact take
  length : Link.Leaf text compact rsCompactBytes
  span : Link.Leaf text take rsTakeBytes
  select : ∀ op w, runSegment (loadLinked text 0) op 1 (policy+171) w =
    .tail (address (policy+172)) (put w 19 (op.plus (w 8) 40))

/-- s3 names the selected reader. Changing the caller's volatile
    reader argument does not change any saved policy register. -/
def stream (v : Registers) := put v 11 (v 10+40)

variable {domain : Nat → Prop} {v w : Registers} {pc : Nat} {m : RAM}

private theorem readerFrame (frame : Frame domain v w pc m) (q : Nat) (fits : q < 2^64) :
    Frame domain (put v 11 q) w pc m := by
  refine ⟨⟨?_, frame.stack.link, frame.stack.room, frame.stack.mapped⟩, frame.sp, ?_, ?_⟩
  · intro i
    by_cases arg : i = 11
    · rwa [put, if_pos arg]
    rw [put, if_neg arg]
    exact frame.stack.fits i
  · intro i quiet sp free
    have different : i ≠ 11 := by rintro rfl; contradiction
    rw [put, if_neg different]
    exact frame.fixed i quiet sp free
  intro x mem
  have different : x.1 ≠ 11 :=
    (show ∀ x ∈ slots, x.1 ≠ 11 by decide) x mem
  rw [put, if_neg different]
  exact frame.stored x mem

theorem redirect (active : Active domain v w pc m) (top : v 10+352 ≤ 2^64) :
    Active domain (stream v) (put w 19 (rv.plus (w 8) 40)) pc m := by
  refine ⟨readerFrame (active.put 19 _ (by decide)) _ (by omega),
    active.machine, active.dest, active.kind, ?_⟩
  change rv.plus (w 8) 40 = v 10+40
  rw [active.machine]
  exact Nat.mod_eq_of_lt (by omega)

theorem restore (frame : Frame domain (stream v) w pc m) (stack : Stack domain v pc) :
    Frame domain v w pc m := by
  have back := readerFrame frame _ (stack.fits 11)
  rw [show put (stream v) 11 (v 11) = v by
    funext i
    by_cases arg : i = 11 <;> simp only [stream, put, arg, ↓reduceIte]] at back
  exact back

theorem answer {text : List Nat} {s : Cpu}
    (result : Answer text domain s (stream v) pc m false) : Answer text domain s v pc m false := by
  obtain ⟨n, t, kept, status, hit⟩ := result
  exact ⟨n, t, (Preserved.put_reg v 11 _ rfl).trans kept, status, hit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arg
