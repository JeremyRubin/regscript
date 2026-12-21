import RegScript.Nano.Bank.Removal

set_option maxRecDepth 8192

namespace RegScript.NanoBase.WalkBank
open OperandFrame ControlBranch

/-- Compact the age rows or clear the oldest one. Set the new count
only after the row mutation. -/
structure Retired (count : Layout 64 m) (rs : List (Layout Width m)) (n : Nat) (oldest : Bool) (f g : Frame m) : Prop where
  length : count.get g=fun j => (n-1).testBit j.val
  rows : rowsAt rs g=(if oldest then (rowsAt rs f).dropLast else (rowsAt rs f).drop 1)++[fun _ => false]
  outside : ∀ j,count.localPin j=none → (∀ r∈rs,r.localPin j=none) → g j=f j

private theorem constant (p : Layout w m) (v : Frame w) (f : Frame m) :
    run (p.link (Product.constant v)) f=some (p.put f v) := by
  rw [Layout.link_eq,Product.constant_eq];rfl

private theorem select (k : Bool) (a b : Body m) (f x y : Frame m) (yes : run a f=some x) (no : run b f=some y) :
    run (if k then a else b) f=some (if k then x else y) := by cases k <;> assumption

private def erase (head last : Layout Width m) (tail : List (Layout Width m)) (oldest : Bool) :=
  if oldest then last.link (Product.constant (fun _ => false)) else removeYoung head tail
private def result (head last : Layout Width m) (tail : List (Layout Width m)) (oldest : Bool) (f : Frame m) :=
  if oldest then last.put f (fun _ => false) else popped head tail f

private theorem erase_eq (head last : Layout Width m) (tail : List (Layout Width m)) (oldest : Bool) (f : Frame m)
    (apart : (head::tail).Pairwise before) : run (erase head last tail oldest) f=some (result head last tail oldest f) :=
  select oldest (last.link (Product.constant (fun _ => false))) (removeYoung head tail) f (last.put f (fun _ => false))
    (popped head tail f) (constant last (fun _ => false) f) (removeYoung_eq head tail f apart)

private theorem updateCount (count : Layout w m) (a : Body m) (f mid : Frame m) (n : Nat) (first : run a f=some mid) :
    run (a.seq (setWord count n)) f=some (count.put mid fun i => n.testBit i.val) := by
  change (run a f).bind (run (setWord count n))=_
  rw [first];exact constant count (fun j => n.testBit j.val) mid

theorem retire (head last : Layout Width m) (tail pre : List (Layout Width m)) (count : Layout 64 m)
    (n : Nat) (oldest : Bool) (f : Frame m) (lastAt : head::tail=pre++[last])
    (apart : (head::tail).Pairwise before) (countOff : ∀ r∈head::tail,before r count) :
    let update := if oldest then last.link (Product.constant (fun _ => false)) else removeYoung head tail
    ∃ g,run (update.seq (setWord count (n-1))) f=some g ∧ Retired count (head::tail) n oldest f g := by
  intro update
  let mid := result head last tail oldest f
  let g := count.put mid (fun i => (n-1).testBit i.val)
  have rowViews : rowsAt (head::tail) g=rowsAt (head::tail) mid := by
    apply List.map_congr_left
    intro r mem
    funext j
    simp [g,Layout.put,Layout.get,countOff r mem j]
  refine ⟨g,updateCount count (erase head last tail oldest) f mid (n-1) (erase_eq head last tail oldest f apart),Layout.get_put ..,?_,?_⟩
  · rw [rowViews]
    cases oldest
    · exact popped_rows head tail f apart
    · have off : ∀ r∈pre,before r last := by
        rw [lastAt,List.pairwise_append] at apart
        intro r h;exact apart.2.2 _ h _ (by simp)
      rw [lastAt]
      change rowsAt (pre++[last]) (last.put f _)=(rowsAt (pre++[last]) f).dropLast++_
      rw [clearOldest_rows pre last f off]
      simp [rowsAt]
  · intro j off outside
    change count.put mid _ j=_
    rw [Layout.put,off]
    cases oldest
    · exact popped_outside head tail f j outside
    · have clear := outside last (by rw [lastAt];simp)
      simp [mid,result,Layout.put,clear]

end RegScript.NanoBase.WalkBank
