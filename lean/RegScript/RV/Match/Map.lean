import RegScript.RV.Match.Run

namespace RegScript.RVPagedMatch
open RV64 Zstd

private theorem Copies.map {base capacity fuel left : Nat} {tr : Trace} {m : RAM}
    {p q : Trace → RAM → Prop}
    (calls : Copies base capacity fuel p left tr m) (imp : ∀ t a, p t a → q t a) :
    Copies base capacity fuel q left tr m := by
  induction calls with
  | done complete => exact .done (imp _ _ complete)
  | call safe _ ih => exact .call safe ih

private theorem VisitThen.map {h : Prefix}
    {f out base start last visitor ctx pos n : Nat} {watch : Nat → Prop} {written m : RAM} {tr : Trace}
    {p q : Trace × RAM → Prop}
    (visit : VisitThen h f out base start last visitor ctx pos n watch written p tr m)
    (imp : ∀ run, p run → q run) :
    VisitThen h f out base start last visitor ctx pos n watch written q tr m := by
  unfold VisitThen at visit ⊢
  dsimp only at visit ⊢
  split
  · next due =>
    rw [if_pos due] at visit
    obtain ⟨args, jump, link, arg, page, ptr, count, cursor, bytes, next⟩ := visit
    exact ⟨args, jump, link, arg, page, ptr, count, cursor, bytes,
      fun t ram saved intact kept => imp _ (next t ram saved intact kept)⟩
  · next skip =>
    rw [if_neg skip] at visit
    exact imp _ visit

/-- Change the final postcondition without changing any intermediate
copy, visitor observation or host return obligation. -/
theorem Pieces.map {h : Prefix} {f out base start last visitor ctx dist pos : Nat}
    {watch : Nat → Prop} {bytes : RAM} {ns : List Nat} {run : Trace × RAM} {p q : Trace → RAM → Prop}
    (calls : Pieces h f out base start last visitor ctx dist watch p pos bytes ns run)
    (imp : ∀ t a, p t a → q t a) :
    Pieces h f out base start last visitor ctx dist watch q pos bytes ns run := by
  induction ns generalizing pos bytes run with
  | nil =>
    rw [Pieces] at calls ⊢
    exact imp _ _ calls
  | cons n ns ih =>
    rw [Pieces] at calls ⊢
    exact calls.map fun _ _ visit => visit.map fun _ later => ih later

end RegScript.RVPagedMatch
