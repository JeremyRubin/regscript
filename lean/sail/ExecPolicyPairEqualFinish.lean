import ExecPolicyPairEqualFinishCode

/-! EQUAL reaches the ordinary Boolean writer with the comparison of
  the two logical byte strings. Equal nonempty lengths go through the
  linked memcmp import, whose arguments may overlap. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel p q putBool : Nat} {xs ys : Bytes}

private theorem sameBytes (first : SourceOp.Borrow domain m p xs)
    (second : SourceOp.Borrow domain m q ys) (sizes : xs.length = ys.length) :
    (∀ i < xs.length, readLE m 1 (p + i) = readLE m 1 (q + i)) ↔ xs = ys := by
  constructor
  · intro eq
    apply List.ext_getElem sizes
    intro i a b
    apply UInt8.toNat_inj.mp
    rw [← first.bytes i _ (List.getElem?_eq_getElem a),
      ← second.bytes i _ (List.getElem?_eq_getElem b)]
    exact eq i a
  rintro rfl i a
  rw [first.bytes i _ (List.getElem?_eq_getElem a), second.bytes i _ (List.getElem?_eq_getElem a)]

private theorem EqualFinish.resume (code : EqualFinish (loadLinked text 0) policy)
    (writer : Unary.Code (loadLinked text 0) policy putBool) (image : Link.Image text)
    (active : Active domain v w pc m)
    (ready : Ready s t (ptr (policy+508))) (mem : Covers s m domain)
    (same : Restores w t) (equal : t 10 = 0 ↔ xs = ys) :
    Unary.AtPut text domain s v pc policy putBool m (xs == ys) := by
  have run : Link.AtPC text domain s 2 (policy+959) (put t 12 (rv.ltU (t 10) 1)) m := by
    apply image.segment (by decide) ready mem
    rw [code.result]
    exact Link.Reaches.tail _ _ _ _
  have frame : Frame domain v t pc m :=
    ⟨active.stack, (same 2 (by decide) rfl).trans active.sp,
      fun i quiet sp outside => (same i (by rintro rfl; exact outside (by decide)) quiet).trans
        (active.fixed i quiet sp outside), active.stored⟩
  apply writer.transfer image run (frame.put 12 _ (by decide))
    ((same 8 (by decide) rfl).trans active.machine) ((same 9 (by decide) rfl).trans active.dest)
  change sltu (t 10) 1 = _
  by_cases eq : xs = ys
  · rw [equal.mpr eq, eq, beq_self_eq_true]
    rfl
  rw [beq_eq_false_iff_ne.mpr eq, sltu, if_neg (by have := mt equal.mp eq; omega)]
  rfl

def EqualOutput (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy putBool : Nat) (m : RAM) (xs ys : Bytes) :=
  Unary.AtPut text domain s v pc policy putBool m (xs == ys) ∨
    ∃ fuel u, Link.AtPC text domain s fuel 49155 u m ∧ Link.CompareCall domain u (policy+508) ∧
      ∀ back t, Ready back t (ptr (policy+508)) → Covers back m domain →
        Restores u t → Link.CompareResult m u t →
        Unary.AtPut text domain back v pc policy putBool m (xs == ys)

theorem EqualFinish.run (code : EqualFinish (loadLinked text 0) policy)
    (writer : Unary.Code (loadLinked text 0) policy putBool) (image : Link.Image text)
    (active : Active domain v w pc m) (first : Span domain v m 16 p xs)
    (second : Span domain v m 560 q ys) (size : w 12 = xs.length)
    (hit : Link.AtPC text domain s fuel
      (if xs.length ≠ ys.length then policy+958 else policy+503) w m) :
    EqualOutput text domain s v pc policy putBool m xs ys := by
  by_cases unequal : xs.length ≠ ys.length
  · rw [if_pos unequal] at hit
    have next := hit.then_tail image (by decide) (code.mismatch rv w)
    left
    rw [beq_eq_false_iff_ne.mpr (show xs ≠ ys from fun e => unequal (congrArg List.length e))]
    exact writer.transfer image next (active.put 12 _ (by decide)) active.machine active.dest rfl
  rw [if_neg unequal] at hit
  have lengths : xs.length = ys.length := by omega
  have test := code.empty w
  rw [size] at test
  by_cases zero : xs.length = 0
  · rw [if_pos zero] at test
    have next := (hit.then_tail image (by decide) test).then_tail image (by decide) (code.matchEmpty rv w)
    left
    rw [List.length_eq_zero_iff.mp zero, List.length_eq_zero_iff.mp (lengths.symm.trans zero)]
    exact writer.transfer image next (active.put 12 _ (by decide)) active.machine active.dest rfl
  rw [if_neg zero] at test
  have start := hit.then_tail image (by decide) test
  have := active.stack.top
  have := active.stack.fits 2
  let r := put (put w 10 p) 11 q
  have args : Link.AtPC text domain s (fuel+3) (policy+506) r m := by
    apply start.then_segment image (k := 2) (by decide)
    rw [code.args, active.sp,
      show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 560 = base v+560 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) first.pointer ?_
    exact Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega))
      second.pointer (Link.Reaches.tail _ _ _ _)
  let u := put r 1 (address (policy+508))
  have call : Link.AtPC text domain s (fuel+5) 49155 u m :=
    args.then_tail image (by decide) (Replay.direct_call code.target _)
  have held : Active domain v u pc m :=
    ⟨((active.put 10 p (by decide)).put 11 q (by decide)).put 1 _ (by decide),
      active.machine, active.dest, active.kind, active.reader⟩
  have n : u 12 = xs.length := size
  have abi : Link.CompareCall domain u (policy+508) := by
    refine ⟨rfl, by rw [n]; exact zero, ?_, ?_, ?_, ?_⟩
    · rw [n]; exact Nat.le_of_lt first.value.room
    · rw [n]; exact first.value.mapped
    · rw [n, lengths]; exact Nat.le_of_lt second.value.room
    rw [n, lengths]; exact second.value.mapped
  right
  refine ⟨_, u, call, abi, ?_⟩
  intro back t ready mem same result
  have equal := result.equal
  rw [n] at equal
  exact code.resume writer image held ready mem same
    (equal.trans (sameBytes first.value second.value lengths))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
