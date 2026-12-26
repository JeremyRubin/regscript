import ExecPolicyArgCode
import ExecPolicySizeTail
import InputStreamPayload

/-! A truncated argument fails in rs_take after the debit. A valid
  one borrows the next n witness bytes without copying them, including
  when the payload is empty. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arg

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Verifier WalkBatch.Preflight

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {pc policy compact take operand writer fuel p total pos n : Nat} {rest : List UInt8}

private theorem Code.invoke (code : Code text policy compact take)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+191) w m)
    (live : Active domain (stream v) w pc m) (len : w 11 = n)
    (stack : Stack domain v pc) (above : v 2 ≤ v 10)
    (top : v 10+352 ≤ 2^64) (header : Mapped domain 24 (v 10+40))
    (input : StreamView domain v m p total pos rest) :
    let z := Take.after m (v 10+40) (base v+16) p pos n rest.length
    ∃ u, Frame domain v u pc z ∧ u 8 = v 10 ∧ u 9 = v 13 ∧
      u 10 = (if n ≤ rest.length then 1 else 0) ∧
      Link.AtPC text domain s (fuel+22) (policy+195) u z := by
  have setup := hit.then_tail image (by decide) (code.common.span rv w)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.common.call _)
  have := stack.top
  let t := put (put (put w 12 (rv.plus (w 2) 16)) 10 (rv.plus (w 19) 0)) 1 (address (policy+195))
  have rd : t 10 = v 10+40 := by
    change rv.plus (w 19) 0 = _
    rw [show w 19 = v 10+40 from live.reader]
    exact Nat.mod_eq_of_lt (by omega)
  have out : t 12 = base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [show w 2 = base v from live.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have size : t 11 = n := len
  have fits : pos+rest.length < 2^64 := by
    rw [← input.remaining, ← input.size]
    exact read_fits m 8 _
  obtain ⟨_, steps, ready, mem⟩ := call
  obtain ⟨u, kept, status, cpu, done, result⟩ := verifier_take (r := t) (pc := policy+195)
    (data := p) code.span ready mem rfl (by omega) (by omega) fits (by omega)
    (by rw [rd]; exact header) (by rw [rd]; exact input.pointer)
    (by rw [rd]; exact input.size.trans input.remaining) (by rw [rd]; exact input.position)
  rw [size] at status
  rw [rd, out, size] at result
  have args : Frame domain v t pc m :=
    (((restore live.toFrame stack).put 12 _ (by decide)).put 10 _ (by decide)).put 1 _ (by decide)
  refine ⟨u, args.keep kept ?_, (kept 8 rfl).trans live.machine, (kept 9 rfl).trans live.dest,
    status, cpu, steps.append done, result⟩
  exact fun i lo hi => Take.outside _ _ _ _ _ _ _ i (by omega) (.inr (by omega))

private theorem Code.transfer (code : Code text policy compact take)
    (handler : Move.Code (loadLinked text 0) policy operand writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+196) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dest : w 9 = v 13)
    (ptr : readLE m 8 (base v+16) = p) (len : readLE m 8 (base v+24) = rest.length)
    (value : SourceOp.Borrow domain m p rest) :
    ∃ f t, Move.Write domain v t pc policy m p rest ∧
      (∀ i, t i < 2^64) ∧ Link.AtPC text domain s f writer t m := by
  have := frame.stack.top
  have := frame.stack.fits 2
  let t := put (put w 12 p) 13 rest.length
  have next : Link.AtPC text domain s (fuel+3) (policy+696) t m := by
    apply hit.then_segment image (by decide)
    rw [code.common.payload, frame.sp,
      show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) ptr
      (.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) len (.tail _ _ _ _))
  have held : Frame domain v t pc m := (frame.put 12 _ (by decide)).put 13 _ (by decide)
  obtain ⟨u, args, entered⟩ := handler.transfer image next held machine dest rfl rfl value
  refine ⟨_, u, args, Size.AtWord.fits entered frame.stack.fits ?_, entered⟩
  intro i other
  exact args.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)

private theorem payload (input : StreamView domain v m p total pos rest)
    (stack : Stack domain v pc) (room : p+total < 2^64)
    (apart : ∀ i, p+pos ≤ i → i < p+total →
      (i < base v ∨ v 2 ≤ i) ∧ (i < v 10 ∨ v 10+352 ≤ i)) :
    SourceOp.Borrow domain (Take.after m (v 10+40) (base v+16) p pos n rest.length)
      (p+pos) (rest.take n) := by
  have := input.remaining
  have := stack.top
  have exactSpan : StreamPayload domain m (p+pos) (rest.take n ++ rest.drop n) := by
    rw [List.take_append_drop]
    exact input.payload
  have bytes := exactSpan.split.1
  have value : SourceOp.Borrow domain m (p+pos) (rest.take n) :=
    ⟨by rw [List.length_take]; omega, bytes.mapped, bytes.bytes⟩
  apply value.keep
  intro i lo hi
  rw [List.length_take] at hi
  obtain ⟨localSpan, cursor⟩ := apart i lo (by omega)
  exact Take.outside _ _ _ _ _ _ _ i (by omega) (.inr (by omega))

theorem Code.consume (code : Code text policy compact take)
    (layout : Layout (loadLinked text 0) policy)
    (handler : Move.Code (loadLinked text 0) policy operand writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+191) w m)
    (live : Active domain (stream v) w pc m) (len : w 11 = n)
    (stack : Stack domain v pc) (above : v 2 ≤ v 10)
    (top : v 10+352 ≤ 2^64) (header : Mapped domain 24 (v 10+40))
    (input : StreamView domain v m p total pos rest) (nonnull : p ≠ 0) (room : p+total < 2^64)
    (apart : ∀ i, p+pos ≤ i → i < p+total →
      (i < base v ∨ v 2 ≤ i) ∧ (i < v 10 ∨ v 10+352 ≤ i)) :
    if rest.length < n then Answer text domain s v pc m false
    else
      let z := Take.after m (v 10+40) (base v+16) p pos n rest.length
      readLE z 8 (v 10+56) = pos+n ∧
      ∃ f t, Move.Write domain v t pc policy z (p+pos) (rest.take n) ∧
        (∀ i, t i < 2^64) ∧ Link.AtPC text domain s f writer t z := by
  obtain ⟨u, frame, machine, dest, ok, next⟩ :=
    code.invoke image hit live len stack above top header input
  have test := code.common.present u
  split
  · rename_i short
    rw [if_neg (by omega)] at ok
    rw [if_pos ok] at test
    have failed := frame.answer (ok := false) layout image (next.then_tail image (by decide) test) ok
    rwa [Take.after, if_neg (by omega)] at failed
  rename_i enough
  have available := Nat.le_of_not_lt enough
  rw [if_pos available] at ok
  rw [if_neg (by omega)] at test
  have := stack.top
  have := input.remaining
  have fits : pos+rest.length < 2^64 := by omega
  have fields := Take.span (rd := v 10+40) (dst := base v+16) m p fits available (by omega)
    (Or.inl (by omega))
  rw [RVReader.borrowed, if_neg nonnull, Nat.mod_eq_of_lt (by omega)] at fields
  exact ⟨Take.cursor _ _ _ _ fits available, code.transfer handler image
    (next.then_tail image (by decide) test) frame machine dest fields.1
    (by rw [List.length_take, Nat.min_eq_left available]; exact fields.2)
    (payload input stack room apart)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arg
