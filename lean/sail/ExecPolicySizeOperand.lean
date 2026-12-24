import ExecPolicySizeTail

/-! For a regular SIZE selector, pass the length returned by rs_source
  to write_word. The borrowed source bytes are never dereferenced. -/
namespace RegScript.RV64.SailProof.PolicyOp.Size

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel operand source word p len n : Nat}
  {sel : UInt8} {bs : List UInt8} {value : Option (List UInt8)}

theorem Code.invoke (code : Code (loadLinked text 0) policy operand word)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+593) w m)
    (frame : Active domain v w pc m) (size : readLE m 8 (base v+24) = n) :
    AtWord text domain s v pc word m n := by
  have := frame.stack.top
  have := frame.stack.fits 2
  have loaded : Link.AtPC text domain s (fuel+1) (policy+594) (put w 12 n) m := by
    apply hit.then_segment image (by decide)
    rw [code.load, frame.sp, show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega))
      size (Link.Reaches.tail _ _ _ _)
  have setup := code.write rv (put w 12 n)
  rw [Replay.direct_call code.target] at setup
  let t := put (Unary.arguments rv (put w 12 n)) 1 (address (policy+598))
  have next : Link.AtPC text domain s (fuel+1+4) word t m :=
    loaded.then_tail image (by decide) setup
  have saved : Frame domain v t pc m := by
    unfold t Unary.arguments
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact frame.toFrame
  refine ⟨policy+598, _, t, next, AtWord.fits next frame.stack.fits ?_, rfl, ?_, ?_, rfl,
    Nat.le_of_eq saved.sp.symm, by rw [saved.sp]; omega, ?_⟩
  · exact fun i away =>
      saved.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)
  · change rv.plus (w 8) 0 = _
    rw [frame.machine]
    exact Nat.mod_eq_of_lt (frame.stack.fits 10)
  · change rv.plus (w 9) 0 = _
    rw [frame.dest]
    exact Nat.mod_eq_of_lt (frame.stack.fits 13)
  rintro r ok back ⟨_, u, kept, value, out⟩ same
  have held := saved.keep kept (fun i lo hi => same i (by rw [saved.sp]; omega) hi)
  exact held.answer layout image (out.then_tail image (by decide) (code.resume u)) value

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc word : Nat) (m : RAM) (length : Option Nat) :=
  ∃ a, (∀ i, (i < base v+16 ∨ base v+32 ≤ i) → a i = m i) ∧
    match length with
    | none => Answer text domain s v pc a false
    | some n => AtWord text domain s v pc word a n

theorem Code.resolved (code : Code (loadLinked text 0) policy operand word)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (frame : Active domain v t pc m) (dest : t 12 = base v+16)
    (read : SourceOp.Reads text domain s t (policy+592) m value) :
    Result text domain s v pc word m (value.map List.length) := by
  cases value with
  | none =>
    obtain ⟨_, w, kept, zero, hit⟩ := read
    have status := code.status w
    rw [if_pos zero] at status
    have held := frame.toFrame.keep kept (fun _ _ _ => rfl)
    exact ⟨m, fun _ _ => rfl, held.answer layout image
      (hit.then_tail image (by decide) status) zero⟩
  | some xs =>
    obtain ⟨p, ⟨_, w, kept, one, hit⟩, bytes, _⟩ := read
    let a := SourceOp.output t p xs.length m
    have same (i : Nat) (away : i < base v+16 ∨ base v+32 ≤ i) : a i = m i :=
      SourceOp.output.keep (by rw [dest]; omega)
    have status := code.status w
    rw [one, if_neg (by decide)] at status
    have := bytes.room
    have fields := SourceOp.output.fields (v := t) (m := m)
      (show p < 2^64 by omega) (show xs.length < 2^64 by omega)
    rw [dest] at fields
    exact ⟨a, same, code.invoke layout image (hit.then_tail image (by decide) status)
      (frame.keep kept (fun i lo hi => same i (by omega))) fields.2⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Size
