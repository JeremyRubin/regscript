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

private structure Live (domain : Nat → Prop) (v w t : Registers) (pc : Nat) (m : RAM)
    (low : Bool) : Prop extends ByteCaller domain v t pc m where
  shift : t 11 = w 11
  first : low = true → t 13 = w 13

private theorem Live.temp (live : Live domain v w t pc m low) (d x : Nat)
    (ok : volatile d = true ∧ d ≠ 11 ∧ (low = true → d ≠ 13)) :
    Live domain v w (put t d x) pc m low := by
  have same : Preserved t (put t d x) := .put_reg _ _ _ ok.1
  exact ⟨⟨live.toFrame.put d x (.inl ok.1), (same 8 rfl).trans live.machine,
    (same 9 rfl).trans live.dest, (same 18 rfl).trans live.reader⟩,
    (if_neg ok.2.1.symm).trans live.shift, fun h => (if_neg (ok.2.2 h).symm).trans (live.first h)⟩

private theorem Reader.loop {b : UInt8} {a : Nat}
    (code : Reader (loadLinked text 0) start low) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+entry low+5) t m)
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
        (if u 10 ≠ t (limit low) then start+entry low+5 else start+entry low+10) u m := by
      apply hit.then_segment image (by decide)
      rw [code.byte, ptr, show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi =>
        value.mapped k lo (by simp only [List.length_cons]; omega)) (value.bytes 0 b rfl) ?_
      change Link.Reaches domain (if u 10 ≠ t (limit low) then _ else _) _ _
      split <;> exact Link.Reaches.tail _ _ _ _
    first
    | rw [List.length_nil] at endPtr
      rw [if_neg (by omega)] at step
      exact ⟨_, _, held, result, step.then_tail image (by decide) (code.jump u)⟩
    | rename_i c cs ih
      rw [if_pos (by omega)] at step
      exact ih step held value.tail next (by rw [List.length_cons]; omega) result

private theorem Reader.run (code : Reader (loadLinked text 0) start low)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+entry low) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (ptr : readLE m 8 (base v+slot low) = p) (size : readLE m 8 (base v+(slot low+8)) = xs.length)
    (value : SourceOp.Borrow domain m p xs) (bound : xs.length ≤ 8) :
    ∃ n u, Live domain v w u pc m low ∧ u (acc low) = VM.unsigned xs ∧
      Link.AtPC text domain s n (start+done low) u m := by
  have := active.stack.top
  have := active.stack.fits 2
  have small : slot low+16 ≤ 1648 := by cases low <;> decide
  let t := put w (limit low) xs.length
  have entryLive : Live domain v w w pc m low := ⟨active, rfl, fun _ => rfl⟩
  have held : Live domain v w t pc m low :=
    entryLive.temp _ _ (by cases low <;> decide)
  have test : Link.AtPC text domain s (fuel+2)
      (if xs.length = 0 then start+(done low-1) else start+entry low+2) t m := by
    apply hit.then_segment image (by decide)
    rw [code.size, active.sp, show rv.plus (base v) (slot low+8) = base v+(slot low+8)
      from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) size ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases zero : xs.length = 0
  · rw [if_pos zero] at test
    have next := test.then_tail image (by decide) (code.empty rv t)
    refine ⟨_, _, held.temp _ _ (by cases low <;> decide), ?_, next⟩
    rw [List.length_eq_zero_iff.mp zero]
    exact if_pos rfl
  rw [if_neg zero] at test
  let u := init low rv t p
  have next : Link.AtPC text domain s (fuel+5) (start+entry low+5) u m := by
    apply test.then_segment image (k := 3) (by decide)
    rw [code.pointer, held.sp, show rv.plus (base v) (slot low) = base v+slot low
      from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) ptr
      (Link.Reaches.tail _ _ _ _)
  have live : Live domain v w u pc m low := by
    unfold u init
    iterate 3 refine Live.temp ?_ _ _ (by cases low <;> decide)
    exact held
  have stop : u (limit low) = p+xs.length := by
    have eq : rv.plus p xs.length = p+xs.length := Nat.mod_eq_of_lt value.room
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
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+207) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (shiftReg : w 11 = shift)
    (first : readLE m 8 (base v+536) = p) (left : readLE m 8 (base v+544) = xs.length)
    (second : readLE m 8 (base v+16) = q) (right : readLE m 8 (base v+24) = ys.length)
    (x : SourceOp.Borrow domain m p xs) (y : SourceOp.Borrow domain m q ys)
    (highBound : xs.length ≤ 8) (lowBound : ys.length ≤ 8) :
    ∃ n u, ByteCaller domain v u pc m ∧ u 11 = shift ∧ u 13 = VM.unsigned xs ∧
      u 12 = VM.unsigned ys ∧ Link.AtPC text domain s n (start+600) u m := by
  obtain ⟨_, _, high, a, next⟩ := code.high.run image hit active mapped first left x highBound
  obtain ⟨_, _, low, b, done⟩ :=
    code.low.run image next high.toByteCaller mapped second right y lowBound
  exact ⟨_, _, low.toByteCaller, low.shift.trans (high.shift.trans shiftReg),
    (low.first rfl).trans a, b, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.JoinWords
