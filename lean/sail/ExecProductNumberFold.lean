import ExecProductNumberCode
import ExecPolicyNumberFold

/-! All four numeric conversions use a left-to-right fold.
  Reading the first addend reuses s3, but leaves both product
  limbs in s4 and s5 intact. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace NumberCode

variable {domain : Nat → Prop} {v w t : Registers} {m : RAM} {s : Cpu} {text : List Nat}
  {pc product fuel p : Nat} {arg : Operand} {xs : Bytes}

structure Live (domain : Nat → Prop) (v w t : Registers) (pc : Nat) (m : RAM)
    (arg : Operand) : Prop extends Context domain v t pc m where
  third : arg.reg ≠ 19 → t 19 = w 19
  low : t 20 = w 20
  first : arg.reg ≠ 21 → t 21 = w 21

theorem Live.init (arg : Operand) (active : Context domain v w pc m) :
    Live domain v w w pc m arg := ⟨active, fun _ => rfl, rfl, fun _ => rfl⟩

theorem Live.temp (live : Live domain v w t pc m arg) (d x : Nat) (ok : volatile d = true) :
    Live domain v w (put t d x) pc m arg := by
  have same : Preserved t (put t d x) := .put_reg _ _ _ ok
  exact ⟨⟨live.toFrame.put d x (.inl ok), (same 9 rfl).trans live.machine,
    (same 8 rfl).trans live.dest, (same 18 rfl).trans live.reader⟩,
    fun ne => (same 19 rfl).trans (live.third ne), (same 20 rfl).trans live.low,
    fun ne => (same 21 rfl).trans (live.first ne)⟩

theorem Live.set (live : Live domain v w t pc m arg) (x : Nat) :
    Live domain v w (put t arg.reg x) pc m arg := by
  refine ⟨?_, fun ne => (if_neg ne.symm).trans (live.third ne), ?_,
    fun ne => (if_neg ne.symm).trans (live.first ne)⟩
  · cases arg <;> exact ⟨live.toFrame.put _ _ (by decide), live.machine, live.dest, live.reader⟩
  cases arg <;> exact live.low

abbrev Converted (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v w : Registers) (pc product : Nat) (m : RAM) (arg : Operand) (x : UInt64) :=
  ∃ n t, Context domain v t pc m ∧ (arg.reg ≠ 19 → t 19 = w 19) ∧ t 20 = w 20 ∧
    (arg.reg ≠ 21 → t 21 = w 21) ∧ t arg.reg = x.toNat ∧
    Link.AtPC text domain s n (product+arg.done) t m

theorem Live.result {x : UInt64} (live : Live domain v w t pc m arg)
    (value : t arg.reg = x.toNat)
    (hit : Link.AtPC text domain s fuel (product+arg.done) t m) :
    Converted text domain s v w pc product m arg x :=
  ⟨_, _, live.toContext, live.third, live.low, live.first, value, hit⟩

private theorem loop {b : UInt8} {a : Nat}
    (code : NumberCode (loadLinked text 0) product arg) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (product+(arg.done-5)) t m)
    (live : Live domain v w t pc m arg) (value : SourceOp.Borrow domain m p (b::xs))
    (ptr : t arg.ptrReg = p) (endPtr : t arg.lenReg = p+(b::xs).length)
    (acc : t arg.reg = a.toUInt64.toNat) :
    Converted text domain s v w pc product m arg
      ((b::xs).foldl (fun n d => n*256+d.toNat) a).toUInt64 := by
  induction xs generalizing p a b t fuel with
  | _ =>
    have := value.room
    simp only [List.length_cons] at this endPtr
    let u := advance arg rv t b.toNat
    have held : Live domain v w u pc m arg :=
      (((live.temp arg.tmpReg _ (by cases arg <;> rfl)).set _).temp arg.ptrReg _
        (by cases arg <;> rfl)).set _
    have next : u arg.ptrReg = p+1 := by
      have step : rv.plus (t arg.ptrReg) 1 = p+1 := by rw [ptr]; exact Nat.mod_eq_of_lt (by omega)
      cases arg <;> exact step
    have limit : u arg.lenReg = t arg.lenReg := by cases arg <;> rfl
    have word : u arg.reg = (a*256+b.toNat).toUInt64.toNat := by
      have eq := PolicyOp.Number.joined a b
      rw [← acc] at eq
      cases arg <;> exact eq
    have step : Link.AtPC text domain s (fuel+5)
        (if u arg.ptrReg ≠ t arg.lenReg then product+(arg.done-5) else product+arg.done) u m := by
      apply hit.then_segment image (by decide)
      rw [code.byte, ptr, show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi =>
        value.mapped k lo (by simp only [List.length_cons]; omega)) (value.bytes 0 b rfl) ?_
      change Link.Reaches domain (if u arg.ptrReg ≠ t arg.lenReg then _ else _) _ _
      split <;> exact Link.Reaches.tail _ _ _ _
    first
    | rw [List.length_nil] at endPtr
      rw [if_neg (by omega)] at step
      exact held.result word step
    | rename_i c cs ih
      rw [if_pos (by omega)] at step
      exact ih step held value.tail next (by rw [List.length_cons]; omega) word

theorem read (code : NumberCode (loadLinked text 0) product arg) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (product+(arg.done-8)) t m)
    (live : Live domain v w t pc m arg) (span : Span domain v m p xs)
    (size : t arg.lenReg = xs.length) (nonempty : xs.length ≠ 0) :
    Converted text domain s v w pc product m arg (VM.unsigned xs).toUInt64 := by
  have := live.stack.top
  have := live.stack.fits 2
  let u := start arg rv t p
  have step : Link.AtPC text domain s (fuel+3) (product+(arg.done-5)) u m := by
    apply hit.then_segment image (by decide)
    rw [code.init, live.sp, show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => live.stack.mapped k (by omega) (by omega)) span.pointer
      (Link.Reaches.tail _ _ _ _)
  have held : Live domain v w u pc m arg :=
    ((live.set _).temp arg.ptrReg _ (by cases arg <;> rfl)).temp arg.lenReg _ (by cases arg <;> rfl)
  have limit : u arg.lenReg = p+xs.length := by
    have address : rv.plus p (t arg.lenReg) = p+xs.length := by
      rw [size]
      exact Nat.mod_eq_of_lt span.value.room
    cases arg <;> exact address
  cases xs with
  | nil => contradiction
  | cons b xs =>
    exact code.loop (a := 0) image step held span.value (by cases arg <;> rfl) limit
      (by cases arg <;> rfl)

end NumberCode

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
