import WalkSpanFields

/-! Keep the unread length words and the already resolved spans
  disjoint throughout the in-place conversion. -/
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

def Widths (v : Registers) (m : RAM) (i : Nat) (sizes : List Nat) :=
  ∀ j n, sizes[j]? = some n → readLE m 8 (row v (i+j)+8) = n

structure HasSpan (v : Registers) (m : RAM) (origin i : Nat) (span : Span) : Prop where
  pointer : readLE m 8 (row v i) = origin+span.start
  size : readLE m 8 (row v i+8) = span.size

def HasSpans (v : Registers) (m : RAM) (origin i : Nat) (spans : List Span) :=
  ∀ j span, spans[j]? = some span → HasSpan v m origin (i+j) span

def PriorSpan (v : Registers) (m : RAM) (origin i : Nat) (prior : Option Span) :=
  ∀ span, prior = some span → ∃ j, i = j+1 ∧ HasSpan v m origin j span

def SpanWrites (v : Registers) (i : Nat) (a m : RAM) :=
  ∀ k, (k < v 2+10080 ∨ v 2+10088 ≤ k) →
    (∀ j, i ≤ j → j < 255 → k < row v j ∨ row v j+16 ≤ k) → a k = m k

theorem SpanWrites.prepend (tail : SpanWrites v (i+1) z a)
    (head : SpanChanges v (row v i) a m) (small : i < 255) : SpanWrites v i z m :=
  fun k rd outside => (tail k rd (fun j h b => outside j (by omega) b)).trans
    (head k (outside i (by omega) small) rd)

theorem Widths.tail (before : Widths v m i (n::sizes))
    (small : i+(n::sizes).length ≤ 255) (change : SpanChanges v (row v i) a m) :
    Widths v a (i+1) sizes := by
  intro j width found
  have bound : j < sizes.length := List.getElem?_eq_some_iff.mp found |>.choose
  rw [List.length_cons] at small
  rw [show i+1+j = i+(j+1) by omega]
  refine (read_same _ _ ?_).trans (before (j+1) _ found)
  intro k lo hi
  unfold row at lo hi
  exact change k (by unfold row; omega) (by omega)

theorem HasSpans.cons (head : HasSpan v a origin i span) (small : i < 255)
    (same : SpanWrites v (i+1) z a) (tail : HasSpans v z origin (i+1) spans) :
    HasSpans v z origin i (span::spans) := by
  intro j field found
  cases j with
  | zero =>
    cases found
    refine ⟨(read_same _ _ ?_).trans head.pointer, (read_same _ _ ?_).trans head.size⟩
    all_goals
      intro k lo hi
      unfold row at lo hi
      exact same k (by omega) (by intro j gt h; unfold row; omega)
  | succ j =>
    rw [show i+(j+1) = i+1+j by omega]
    exact tail j _ found

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
