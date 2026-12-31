import ExecTapFrame
import ExecTapOrder

/-! Either descriptor may point at the 32-byte output. The descriptor writes leave both sources readable through the end of the SHA input loop. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}
  {first : Bool} {post : Cpu → Prop} {raw : RAM} {len depth cap count : Nat}
  {siblings : List Bytes}

structure Span (domain : Nat → Prop) (sp : Nat) (m : RAM) (p : Nat) (xs : Bytes) : Prop where
  size : xs.length = 32
  source : SourceOp.Borrow domain m p xs
  separate : p+32 ≤ sp-720 ∨ sp+33 ≤ p

theorem Span.room (h : Span domain sp m p xs) : p+32 < 2^64 := by
  have := h.source.room
  rw [h.size] at this
  exact this

theorem Span.mapped (h : Span domain sp m p xs) : Mapped domain 32 p := by
  rw [← h.size]
  exact h.source.mapped

theorem Span.keep (h : Span domain sp m p xs)
    (same : ∀ j, j < sp ∨ sp+32 ≤ j → a j = m j) : Span domain sp a p xs := by
  have := h.separate
  have := h.size
  exact ⟨h.size,h.source.keep (fun j lo hi => same j (by omega)),h.separate⟩

def pair (m : RAM) (sp p q : Nat) (reverse : Bool) :=
  let dst := if reverse then sp+16 else sp
  let other := if reverse then sp else sp+16
  let a := storeLE (storeLE m 8 dst p) 8 (dst+8) 32
  storeLE (storeLE a 8 other q) 8 (other+8) 32

theorem pair.keep {reverse : Bool} (free : i < sp ∨ sp+32 ≤ i) :
    pair m sp p q reverse i = m i := by
  unfold pair
  cases reverse <;> simp only [Bool.false_eq_true,↓reduceIte]
  all_goals iterate 4 rw [store_outside _ _ _ _ _ (by omega)]

def Parts (domain : Nat → Prop) (sp : Nat) (m : RAM) (xs ys : Bytes) :=
  SegmentOp.Descriptors domain m sp (order xs ys) (fun q n => q+n ≤ sp-720 ∨ sp ≤ q)

private theorem descriptors (left : Span domain sp m p xs) (right : Span domain sp m q ys)
    (front : readLE m 8 sp = p) (size : readLE m 8 (sp+8) = 32)
    (back : readLE m 8 (sp+16) = q) (len : readLE m 8 (sp+24) = 32) :
    SegmentOp.Descriptors domain m sp [xs,ys] (fun r n => r+n ≤ sp-720 ∨ sp ≤ r) := by
  intro j bs item
  rcases j with _|(_|j)
  · have eq : xs = bs := Option.some.inj item
    subst bs
    have := left.size
    have := left.separate
    exact ⟨p,front,size.trans left.size.symm,left.source,by omega,by omega⟩
  · have eq : ys = bs := Option.some.inj item
    subst bs
    have := right.size
    have := right.separate
    exact ⟨q,back,len.trans right.size.symm,right.source,by omega,by omega⟩
  simp at item

theorem pair.left (left : Span domain sp m p xs) (right : Span domain sp m q ys)
    (sorted : order xs ys = [xs,ys]) : Parts domain sp (pair m sp p q false) xs ys := by
  have := left.room
  have := right.room
  unfold Parts
  rw [sorted]
  refine descriptors (left.keep (fun _ => pair.keep)) (right.keep (fun _ => pair.keep)) ?_ ?_ ?_ ?_
  all_goals
    simp only [pair,Bool.false_eq_true, ↓reduceIte]
    repeat rw [Verifier.read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)

theorem pair.right (left : Span domain sp m p xs) (right : Span domain sp m q ys)
    (sorted : order xs ys = [ys,xs]) : Parts domain sp (pair m sp p q true) xs ys := by
  have := left.room
  have := right.room
  unfold Parts
  rw [sorted]
  refine descriptors (right.keep (fun _ => pair.keep)) (left.keep (fun _ => pair.keep)) ?_ ?_ ?_ ?_
  all_goals
    simp only [pair,↓reduceIte]
    repeat rw [Verifier.read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
