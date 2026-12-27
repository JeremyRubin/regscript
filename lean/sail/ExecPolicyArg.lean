import ExecPolicyArgRead
import ExecPolicyArgTake

/-! The length and the value are consumed from one stream. The
  payload starts immediately after the canonical CompactSize prefix.
  Only successful reads are passed to the shared value writer. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arg

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Verifier WalkBatch WalkBatch.Preflight CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {pc policy compact take operand writer fuel p total pos n : Nat}
  {work : Work} {bs rest : List UInt8}

private theorem argumentPrefix (parsed : VM.readCompact bs = some (n, rest)) :
    ∃ xs : List UInt8, bs = xs ++ rest ∧ bs ≠ [] := by
  cases bs with
  | nil => contradiction
  | cons tag tail =>
    have suffix := (RVReader.compact_success 0 0 0 0 tag tail rest n parsed).1
    exact ⟨(tag::tail).take (Wire.compactWidth n),
      by rw [suffix, List.take_append_drop], by simp⟩

private theorem unread (stack : Stack domain v pc) (above : v 2 ≤ v 10)
    (input : StreamView domain v m p total pos bs)
    (apart : ∀ i, p+pos ≤ i → i < p+total →
      (i < base v ∨ v 2 ≤ i) ∧ (i < v 10 ∨ v 10+352 ≤ i))
    (parsed : VM.readCompact bs = some (n, rest))
    (cursor : readLE (Compact.after (v 10+40) (base v+560) p total bs m) 8 (v 10+56) =
      total-rest.length) :
    let a := Compact.after (v 10+40) (base v+560) p total bs m
    pos ≤ total-rest.length ∧ p ≠ 0 ∧
    StreamView domain v (receipt v a (bodyCost work (VM.units n))) p total (total-rest.length) rest := by
  obtain ⟨xs, shape, nonempty⟩ := argumentPrefix parsed
  have remaining := input.remaining
  have nonnull := input.nonnull (by have := List.length_pos_iff.mpr nonempty; omega)
  have := stack.top
  subst bs
  rw [List.length_append] at remaining
  have eq : total-rest.length = pos+xs.length := by omega
  rw [eq] at cursor ⊢
  have after := input.consume (fields := fun i lo hi => Compact.outside i (by omega) (by omega))
    cursor (fun i lo hi => by
      obtain ⟨localSpan, machine⟩ := apart i (by omega) hi
      exact Compact.outside i (by omega) (by omega))
  refine ⟨by omega, nonnull, after.2.keep ?_ ?_⟩
  · exact fun i lo hi => receipt_outside _ _ _ _ (by omega)
  intro i lo hi
  have := (apart i (by omega) hi).2
  exact receipt_outside _ _ _ _ (by omega)

theorem Code.run (code : Code text policy compact take)
    (layout : Layout (loadLinked text 0) policy)
    (handler : Move.Code (loadLinked text 0) policy operand writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+170) w m)
    (active : Active domain v w pc m) (kind : v 12 = 1)
    (data : VerifyMachine domain v m work)
    (input : StreamView domain v m p total pos bs) (room : p+total < 2^64)
    (apart : ∀ i, p+pos ≤ i → i < p+total →
      (i < base v ∨ v 2 ≤ i) ∧ (i < v 10 ∨ v 10+352 ≤ i)) :
    let a := Compact.after (v 10+40) (base v+560) p total bs m
    match VM.readCompact bs with
    | none => Answer text domain s v pc a false
    | some (n, rest) =>
      readLE a 8 (v 10+56) = total-rest.length ∧
      if 520 < n ∨ work.remaining.toNat < VM.units n then Answer text domain s v pc a false
      else
        let charged := receipt v a (bodyCost work (VM.units n))
        if rest.length < n then Answer text domain s v pc charged false
        else
          let z := Take.after charged (v 10+40) (base v+16) p (total-rest.length) n rest.length
          readLE z 8 (v 10+56) = total-rest.length+n ∧
          ∃ f t, Move.Write domain v t pc policy z (p+(total-rest.length)) (rest.take n) ∧
            (∀ i, t i < 2^64) ∧ Link.AtPC text domain s f writer t z := by
  have start := code.read layout image hit active kind data input room
    (fun i lo hi => (apart i lo hi).2)
  cases parsed : VM.readCompact bs with
  | none =>
    rw [parsed] at start
    exact start
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    rw [parsed] at start
    obtain ⟨cursor, check⟩ := start
    refine ⟨cursor, ?_⟩
    by_cases failed : 520 < n ∨ work.remaining.toNat < VM.units n
    · rw [if_pos failed] at check
      rw [if_pos failed]
      exact check
    rw [if_neg failed] at check
    rw [if_neg failed]
    obtain ⟨f, t, held, size, step⟩ := check
    obtain ⟨later, nonnull, remaining⟩ := unread (work := work) active.stack data.above
      input apart parsed cursor
    exact code.consume layout handler image step held size active.stack data.above data.room
      (fun i lo hi => data.mapped i (by omega) (by omega)) remaining nonnull room
      (fun i lo hi => apart i (by omega) hi)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arg
