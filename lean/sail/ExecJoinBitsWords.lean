import ExecJoinBitsWordsCode
import ExecPolicyNumberFold
import RegScript.SLHFields

/-! Each input has passed the eight-byte length check. The shift-and-OR
  loop therefore computes the full unsigned value without truncation.
  A zero-length input goes straight to zero without loading a pointer. -/
namespace RegScript.RV64.SailProof.BaseOp.JoinWords

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t : Registers} {m : RAM} {s : Cpu} {text : List Nat}
  {pc start fuel p q shift : Nat} {low : Bool} {xs ys : List UInt8}

def SavedFields (w t : Registers) := ∀ i, 18 ≤ i → i ≤ 20 → t i = w i

private structure Live (domain : Nat → Prop) (v w t : Registers) (pc : Nat) (m : RAM)
    (low : Bool) : Prop extends Writer domain v t pc m where
  fields : SavedFields w t
  other : t (retained low) = w (retained low)

private theorem Live.temp (live : Live domain v w t pc m low) (d x : Nat)
    (ok : volatile d = true ∧ d ≠ retained low) :
    Live domain v w (put t d x) pc m low := by
  have same : Preserved t (put t d x) := .put_reg _ _ _ ok.1
  refine ⟨⟨live.toFrame.put d x (.inl ok.1), (same 8 rfl).trans live.machine,
    (same 9 rfl).trans live.dest⟩, ?_, (if_neg ok.2.symm).trans live.other⟩
  intro i lo hi
  exact (same i (by simp [volatile]; omega)).trans (live.fields i lo hi)

private theorem Reader.loop {b : UInt8} {a : Nat}
    (code : Reader (loadLinked text 0) start low) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+entry low+4) t m)
    (live : Live domain v w t pc m low) (value : SourceOp.Borrow domain m p (b::xs))
    (ptr : t 10 = p) (endPtr : t (limit low) = p+(b::xs).length)
    (word : t (acc low) = a.toUInt64.toNat) :
    ∃ n u, Live domain v w u pc m low ∧
      u (acc low) = ((b::xs).foldl (fun k d => k*256+d.toNat) a).toUInt64.toNat ∧
      Link.AtPC text domain s n (start+done low) u m := by
  induction xs generalizing p a b t fuel with
  | _ =>
    have := value.room
    simp only [List.length_cons] at this endPtr
    let u := advance low rv t b.toNat
    have held : Live domain v w u pc m low := by
      unfold u advance
      iterate 4 refine Live.temp ?_ _ _ (by cases low <;> decide)
      exact live
    have next : u 10 = p+1 := by
      have step : rv.plus (t 10) 1 = p+1 := by rw [ptr]; exact Nat.mod_eq_of_lt (by omega)
      cases low <;> exact step
    have last : u (limit low) = t (limit low) := by cases low <;> rfl
    have result : u (acc low) = (a*256+b.toNat).toUInt64.toNat := by
      have eq := PolicyOp.Number.joined a b
      rw [← word] at eq
      cases low <;> exact eq
    have step : Link.AtPC text domain s (fuel+5)
        (if u 10 ≠ t (limit low) then start+entry low+4 else start+done low) u m := by
      apply hit.then_segment image (by decide)
      rw [code.byte, ptr, show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi =>
        value.mapped k lo (by simp only [List.length_cons]; omega)) (value.bytes 0 b rfl) ?_
      change Link.Reaches domain (if u 10 ≠ t (limit low) then _ else _) _ _
      split <;> exact Link.Reaches.tail _ _ _ _
    first
    | rw [List.length_nil] at endPtr
      rw [if_neg (by omega)] at step
      exact ⟨_, _, held, result, step⟩
    | rename_i c cs ih
      rw [if_pos (by omega)] at step
      exact ih step held value.tail next (by rw [List.length_cons]; omega) result

private theorem Reader.run (code : Reader (loadLinked text 0) start low)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+entry low) w m)
    (active : Writer domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (ptr : readLE m 8 (base v+slot low) = p) (size : w (limit low) = xs.length)
    (value : SourceOp.Borrow domain m p xs) (bound : xs.length ≤ 8) :
    ∃ n u, Live domain v w u pc m low ∧ u (acc low) = VM.unsigned xs ∧
      Link.AtPC text domain s n (start+done low) u m := by
  have := active.stack.top
  have := active.stack.fits 2
  have small : slot low+16 ≤ 1648 := by cases low <;> decide
  let t := put w (acc low) 0
  have entryLive : Live domain v w w pc m low := ⟨active, fun _ _ _ => rfl, rfl⟩
  have held : Live domain v w t pc m low :=
    entryLive.temp _ _ (by cases low <;> decide)
  have test : Link.AtPC text domain s (fuel+2)
      (if w (limit low) = 0 then start+done low else start+entry low+2) t m := by
    apply hit.then_segment image (by decide)
    rw [code.size]; dsimp only; split <;> exact Link.Reaches.tail _ _ _ _
  rw [size] at test
  by_cases zero : xs.length = 0
  · rw [if_pos zero] at test
    refine ⟨_, _, held, ?_, test⟩
    rw [List.length_eq_zero_iff.mp zero]
    exact if_pos rfl
  rw [if_neg zero] at test
  let u := init low rv t p
  have next : Link.AtPC text domain s (fuel+4) (start+entry low+4) u m := by
    apply test.then_segment image (k := 2) (by decide)
    rw [code.pointer, held.sp, show rv.plus (base v) (slot low) = base v+slot low
      from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) ptr
      (Link.Reaches.tail _ _ _ _)
  have live : Live domain v w u pc m low := by
    unfold u init
    iterate 2 refine Live.temp ?_ _ _ (by cases low <;> decide)
    exact held
  have stop : u (limit low) = p+xs.length := by
    have eq : rv.plus p xs.length = p+xs.length := Nat.mod_eq_of_lt value.room
    rw [← size] at eq ⊢
    cases low <;> exact eq
  have fit : (VM.unsigned xs).toUInt64.toNat = VM.unsigned xs :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (VM.unsigned_lt xs)
      (Nat.pow_le_pow_right (by decide : 0 < 256) bound))
  rw [← fit]
  cases xs with
  | nil => contradiction
  | cons b xs =>
    exact code.loop (a := 0) image next live value (by cases low <;> rfl) stop (by cases low <;> rfl)

theorem run (code : JoinWords (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+174) w m)
    (active : Writer domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (first : readLE m 8 (base v+528) = p) (left : w 12 = xs.length)
    (second : readLE m 8 (base v+8) = q) (right : w 13 = ys.length)
    (x : SourceOp.Borrow domain m p xs) (y : SourceOp.Borrow domain m q ys)
    (highBound : xs.length ≤ 8) (lowBound : ys.length ≤ 8) :
    ∃ n u, Writer domain v u pc m ∧ SavedFields w u ∧ u 11 = VM.unsigned xs ∧
      u 12 = VM.unsigned ys ∧ Link.AtPC text domain s n (start+192) u m := by
  obtain ⟨_, _, high, a, next⟩ := code.high.run image hit active mapped first left x highBound
  obtain ⟨_, _, low, b, done⟩ :=
    code.low.run image next high.toWriter mapped second (high.other.trans right) y lowBound
  exact ⟨_, _, low.toWriter, fun i lo hi => (low.fields i lo hi).trans (high.fields i lo hi),
    low.other.trans a, b, done⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.JoinWords
