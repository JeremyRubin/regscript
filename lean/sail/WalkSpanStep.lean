import WalkSpanFresh
import WalkSpanAlias

/-! Execute the physical choice made by inheritBody. The successful
  split premise rules out a preceding-row load at index zero. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open NanoBase.DirectorySpans

variable {domain : Nat → Prop} {v w t u r : Registers} {site start fuel slot d p addr origin : Nat}
  {m a z : RAM} {wire : List UInt8} {s : Cpu}
  {dir : ReleaseControl.Directory} {bytes text : List Nat}
  {i j n position : Nat} {peak : RoutineDepth.Frames} {body : Nat × List UInt8}
  {rows : List (Nat × List UInt8)} {defs : List ReleaseControl.Routine}
variable {program : List UInt8} {cost size key value : Nat}
variable {take pos len dest back : Nat}
variable {sizes : List Nat} {spans : List Span} {span last : Span} {prior : Option Span}

theorem BodySpans.select (code : BodySpans (loadLinked text 0) site take) (image : Link.Image text)
    (leaf : Link.Leaf text take rsTakeBytes) (args : TableArgs domain v r)
    (hit : Link.AtPC text domain s fuel (site-50) w m) (index : SpanIndex v r w i j)
    (small : i < 255) (reader : ProgramReader v m origin pos program.length)
    (fields : LayoutFields domain v m program origin addr bytes dir) (length : readLE m 8 (row v i+8) = n)
    (old : PriorSpan v m origin i prior) (valid : pos+n ≤ program.length)
    (chosen : ReleaseDirectory.inheritBody n prior ⟨pos,n⟩ = some span) :
    ∃ cost t a, Link.AtPC text domain s cost (site-54) t a ∧ SpanIndex v r t i j ∧
      ProgramReader v a origin (pos+n) program.length ∧ HasSpan v a origin i span ∧
      SpanChanges v (row v i) a m := by
  have first := code.width image args hit index small fields.stack length
  have held := index.set 11 n rfl
  by_cases alias : n = 0
  · rw [alias] at first held chosen ⊢
    rw [if_pos rfl] at first
    obtain ⟨k, rfl, stored⟩ := old span chosen
    obtain ⟨t, a, hit, state, pair, same⟩ :=
      code.copy image args first held small fields.stack stored
    exact ⟨_, _, _, hit, state, reader.alias small same, pair, fun k h _ => same k h⟩
  rw [if_neg alias] at first
  rw [ReleaseDirectory.inheritBody, if_neg alias] at chosen
  cases chosen
  obtain ⟨t, a, done, state, taken⟩ := code.borrow image leaf args first held rfl small reader fields valid
  exact ⟨_, _, _, done, state, taken.reader, ⟨taken.pointer, taken.size⟩, taken.outside⟩

def spanPC (site count : Nat) := if count = 0 then site-40 else site-50

theorem BodySpans.run (code : BodySpans (loadLinked text 0) site take) (image : Link.Image text)
    (leaf : Link.Leaf text take rsTakeBytes) (args : TableArgs domain v r)
    (facts : NanoBase.DirectorySpans.Facts dir program.length) (fields : LayoutFields domain v m program origin addr bytes dir)
    (hit : Link.AtPC text domain s fuel (spanPC site sizes.length) w m)
    (index : SpanIndex v r w i sizes.length) (small : i+sizes.length ≤ 255)
    (reader : ProgramReader v m origin pos program.length)
    (widths : Widths v m i sizes) (old : PriorSpan v m origin i prior)
    (success : split program.length pos sizes prior = some (spans,last)) :
    ∃ cost t a, Link.AtPC text domain s cost (site-40) t a ∧ Steady r t ∧ t 9 = r 9 ∧
      ProgramReader v a origin last.start program.length ∧
      LayoutFields domain v a program origin addr bytes dir ∧
      HasSpans v a origin i spans ∧ SpanWrites v i a m := by
  induction sizes generalizing i m w fuel pos prior spans with
  | nil =>
    cases success
    exact ⟨_, _, _, hit, index.held, index.len, reader, fields,
      by intro j span h; simp at h, fun _ _ _ => rfl⟩
  | cons n sizes ih =>
    simp only [split, bind, Option.bind_eq_some_iff] at success
    obtain ⟨_, guarded, span, chosen, ⟨rest, main⟩, tail, eq⟩ := success
    cases eq
    have fits : pos+n ≤ program.length := by
      by_cases ok : pos+n ≤ program.length
      · exact ok
      simp [guard, ok, failure] at guarded
    have count : i+sizes.length+1 ≤ 255 := by rw [List.length_cons] at small; omega
    have bound : i < 255 := by omega
    rw [spanPC, List.length_cons, if_neg (Nat.succ_ne_zero _)] at hit
    obtain ⟨_, t, a, ready, held, next, stored, change⟩ :=
      code.select image leaf args hit index bound reader fields (widths 0 n rfl) old fits chosen
    obtain ⟨step, advance⟩ := code.bump image args ready held count
    have after := fields.keep change (.inr ⟨i, bound, rfl⟩) facts
    have previous : PriorSpan v a origin (i+1) (some span) := by
      intro other equal
      cases equal
      exact ⟨i, rfl, stored⟩
    obtain ⟨_, _, _, done, saved, len, final, data, resolved, writes⟩ :=
      ih after step advance (by omega) next (widths.tail small change) previous tail
    exact ⟨_, _, _, done, saved, len, final, data,
      HasSpans.cons stored bound writes resolved, writes.prepend change bound⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
