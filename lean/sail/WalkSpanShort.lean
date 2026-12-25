import WalkSpanStep

/-! rs_take rejects an oversized routine without writing the span or the
  cursor. The failed call branches directly to the deque epilogue. -/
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
variable {plan : Plan}

theorem BodySpans.short (code : BodySpans (loadLinked text 0) site take)
    (image : Link.Image text) (leaf : Link.Leaf text take rsTakeBytes)
    (args : TableArgs domain v r) (hit : Link.AtPC text domain s fuel (site-50) w m)
    (index : SpanIndex v r w i j) (small : i < 255)
    (reader : ProgramReader v m origin pos len) (bounds : SpanBounds domain v origin len)
    (length : readLE m 8 (row v i+8) = n) (short : len < pos+n) :
    ∃ steps t, Link.AtPC text domain s steps (site+136) t m ∧ Steady r t ∧ t 10 = 0 := by
  have := reader.valid
  have first := code.width image args hit index small bounds.stack length
  rw [if_neg (show n ≠ 0 by omega)] at first
  have held := index.set 11 n rfl
  obtain ⟨call, same, rd, count, out⟩ := code.callReader image args first held (n := n) rfl small
  have := args.stack.room
  have := args.state
  obtain ⟨t, backAt, abi, zero⟩ := reader.request leaf call (back := site-42)
    rfl rd count out bounds.stack (by omega) bounds.endPtr (by unfold row programReader; omega)
  have tooLong : ¬ n ≤ len-pos := by omega
  rw [Take.after, if_neg tooLong] at backAt
  rw [if_neg tooLong] at zero
  have branch := code.check t
  rw [if_neg (show ¬ t 10 ≠ 0 from fun ne => ne zero)] at branch
  have failed := backAt.then_tail image (by decide) branch
  exact ⟨_, t, failed.then_tail image (by decide) (code.fail t),
    held.held.after (fun k ne quiet => (abi k quiet).trans (same k ne quiet)), zero⟩


private theorem chooseSpan (first : prior = none → (n::sizes).head? ≠ some 0) (pos : Nat) :
    ∃ span, ReleaseDirectory.inheritBody n prior ⟨pos,n⟩ = some span := by
  by_cases alias : n = 0
  · cases prior with
    | none => exact (first rfl (by rw [alias]; rfl)).elim
    | some last => exact ⟨last, if_pos alias⟩
  exact ⟨_, if_neg alias⟩

theorem BodySpans.reject (code : BodySpans (loadLinked text 0) site take)
    (image : Link.Image text) (leaf : Link.Leaf text take rsTakeBytes)
    (args : TableArgs domain v r) (bounds : SpanBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (spanPC site sizes.length) w m)
    (index : SpanIndex v r w i sizes.length) (small : i+sizes.length ≤ 255)
    (reader : ProgramReader v m origin pos len)
    (widths : Widths v m i sizes) (old : PriorSpan v m origin i prior)
    (first : prior = none → sizes.head? ≠ some 0)
    (bad : split len pos sizes prior = none) :
    ∃ steps t a, Link.AtPC text domain s steps (site+136) t a ∧
      Steady r t ∧ t 10 = 0 ∧ SpanWrites v i a m := by
  induction sizes generalizing i m w fuel pos prior with
  | nil => cases bad
  | cons n sizes ih =>
    have count : i+sizes.length+1 ≤ 255 := by rw [List.length_cons] at small; omega
    have bound : i < 255 := by omega
    rw [spanPC, List.length_cons, if_neg (Nat.succ_ne_zero _)] at hit
    by_cases fits : pos+n ≤ len
    · obtain ⟨span, chosen⟩ := chooseSpan first pos
      have failure : split len (pos+n) sizes (some span) = none := by
        cases tail : split len (pos+n) sizes (some span) with
        | none => rfl
        | some pair => simp [split, guard, fits, chosen, tail, bind] at bad
      obtain ⟨_, _, a, ready, held, next, stored, change⟩ :=
        code.select image leaf args hit index bound reader bounds (widths 0 n rfl) old fits chosen
      obtain ⟨step, advance⟩ := code.bump image args ready held count
      have previous : PriorSpan v a origin (i+1) (some span) := by
        intro other equal
        cases equal
        exact ⟨i, rfl, stored⟩
      obtain ⟨_, _, _, done, kept, zero, writes⟩ :=
        ih step advance (by omega) next (widths.tail small change) previous
          (by intro impossible; cases impossible) failure
      exact ⟨_, _, _, done, kept, zero, writes.prepend change bound⟩
    obtain ⟨_, _, done, kept, zero⟩ :=
      code.short image leaf args hit index bound reader bounds (widths 0 n rfl) (by omega)
    exact ⟨_, _, _, done, kept, zero, fun _ _ _ => rfl⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
