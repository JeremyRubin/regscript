import RegScript.RV.Match.Dispatch
import RegScript.ZstdVisitPrefix

namespace RegScript.RVPagedMatch
open RV64 Zstd
open ZstdMatch (copyPieces)

set_option maxRecDepth 8192

/-- The dispatcher can preserve any byte the host leaves untouched
on every invocation, including when there is no enabled visitor. -/
def Host.keeps (host : Host) (p : Nat) : Prop :=
  ∀ args mem, (host.visit args mem).2 p = mem p

/-- Identify the actual callback payload with the logical page even
when the page is later overwritten or the match eventually fails. -/
theorem VisitThen.deliver {host : Host} {h : Prefix}
    {ret visitor ctx f out base start last pos n reserve fuel : Nat}
    {tr : Trace} {written expected m : RAM} {pages : List Delivery}
    {next : Trace × RAM → Prop} {finish : Trace → RAM → Prop}
    (valid : host.Valid ret visitor h f out base start last)
    (visit : VisitThen h f out base start last visitor ctx pos n host.keeps written next tr m)
    (same : ∀ a count, a+count ≤ pos+n →
      (List.range count).map (fun i => written (a+i)) =
        (List.range count).map (fun i => expected (a+i)))
    (cont : ∀ run, next run → ∀ k, reserve ≤ k →
      Delivers host ret visitor finish pages k (run.1.drive run.2))
    (enough : reserve+1 ≤ fuel) :
    Delivers host ret visitor finish
      (if Visit visitor (pos+n) h.size then pageData ctx h.size expected (pos/2048) :: pages
        else pages) fuel (tr.drive m) := by
  unfold VisitThen at visit
  dsimp only at visit
  split
  · rename_i due
    rw [if_pos due] at visit
    obtain ⟨args, jump, _, arg, page, _, count, _, bytes, later⟩ := visit
    obtain ⟨caller, other⟩ := valid.observer due.1
    rw [jump, VisitorBytes] at bytes
    have payload : snapshot args (tr.drive m).2 = pageData ctx h.size expected (pos/2048) := by
      have span : args 11 + args 13 ≤ pos+n := by omega
      rw [snapshot, bytes.2.2.2, same _ _ span, arg, bytes.1, page]
      rfl
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨saved, intact⟩ := valid.page args (tr.drive m).2
      obtain ⟨regs, ram, ran, post⟩ := cont _ (later _ _ saved intact (fun _ hp => hp args _)) fuel (by omega)
      rw [drive_stable] at ran
      refine ⟨regs, ram, ?_, post⟩
      change serve host ret visitor (fuel+1) ((tr.drive m).1, (tr.drive m).2) = _
      rw [jump, serve, if_neg caller, if_neg other,
        if_pos (And.intro rfl due.1)]
      dsimp only
      rw [ran, Option.map_some, payload]
  · rename_i skip
    rw [if_neg skip] at visit
    have result := cont _ visit fuel (by omega)
    rw [drive_stable] at result
    exact result

/-- Budget twelve copies and at most one visitor per fragment. A final
transfer returns to the caller. The dispatcher only sees addresses and
registers, independently of the partition and expected page list. -/
theorem Pieces.deliver {host : Host} {h : Prefix}
    {ret visitor ctx f out base start last pos dist fuel : Nat}
    {bytes expected : RAM} {parts : List Nat} {run : Trace × RAM}
    {finish : Trace → RAM → Prop}
    (valid : host.Valid ret visitor h f out base start last)
    (pieces : Pieces h f out base start last visitor ctx dist host.keeps finish pos bytes parts run)
    (exit : ∀ t m, finish t m → ∃ regs, t = .tail ret regs)
    (backed : parts ≠ [] → 0 < dist ∧ dist ≤ pos)
    (same : ∀ i < pos+parts.sum, copyPieces ZstdCopy.copy bytes pos dist parts i = expected i)
    (enough : 13*parts.length+1 ≤ fuel) :
    Delivers host ret visitor finish
      ((duePages visitor h.size pos parts).map (pageData ctx h.size expected))
      fuel (run.1.drive run.2) := by
  induction parts generalizing pos bytes run fuel with
  | nil =>
    rw [Pieces] at pieces
    obtain ⟨regs, tail⟩ := exit _ _ pieces
    rw [tail] at pieces ⊢
    refine ⟨regs, run.2, ?_, pieces⟩
    cases fuel with
    | zero => omega
    | succ fuel =>
      change serve host ret visitor (fuel+1) (.tail ret regs, run.2) = _
      rw [serve, if_pos rfl]
      rfl
  | cons n ns ih =>
    obtain ⟨positive, bound⟩ := backed (by simp)
    rw [Pieces] at pieces
    rw [List.length_cons] at enough
    rw [List.sum_cons, ← Nat.add_assoc, copyPieces] at same
    rw [duePages]
    simp only [apply_ite (List.map _), List.map_cons]
    refine pieces.deliver (reserve := 13*ns.length+2) valid ?_ (by omega)
    intro t m visit k ge
    refine visit.deliver (reserve := 13*ns.length+1) valid ?_ ?_ ge
    · intro a count span
      exact visit_prefix positive (by omega : dist ≤ pos+n) (rest := ns)
        (fun i hi => same i (by omega)) span
    · intro next recursed j enough'
      exact ih recursed (fun _ => ⟨positive, by omega⟩) same enough'

end RegScript.RVPagedMatch
