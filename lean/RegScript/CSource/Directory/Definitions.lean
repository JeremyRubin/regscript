import RegScript.ReleaseDirectory
import RegScript.CSource.Directory.Lengths

namespace RegScript.ReleaseDirectory

open CSource.DequeRoutines

/-- Completed descriptors are kept newest first. A load from
defs[i - k] therefore reads offset k - 1 in the completed prefix.
`alias_safe` rules out underflow and reads of unwritten entries. -/
def aliasEntry (done : List (Bytes × α)) := done[plan.lookback - 1]?

theorem alias_previous (done : List (Bytes × α)) :
    aliasEntry done = done.head? ∧
    aliasEntry done = done.reverse[done.length - plan.lookback]? := by
  have h : aliasEntry done = done.head? := List.head?_eq_getElem?.symm
  rw [h, show plan.lookback = 1 from rfl]
  exact ⟨rfl, by rw [← List.length_reverse (as := done), ← List.getLast?_eq_getElem?,
    List.getLast?_reverse]⟩

/-- Physical loop for taking a span immediately followed by scanning that
definition. This preserves the caller's exact remaining span at each step. -/
private def scanEntry (scan : Bytes → Option α) (n : Nat) (prev : Option (Bytes × α)) (fresh : Bytes) :=
  if n = 0 then prev else (scan fresh).map (fun a => (fresh,a))

def scanBodies (scan : Bytes → Option α) (sizes : List Nat) (wire : Wire)
    (done : List (Bytes × α) := []) : Option (List Bytes × List α × Bytes) := do
  match sizes with
  | [] => return ([], [], bytes wire)
  | n::ns =>
    guard (n ≤ wire.length)
    let pair ← scanEntry scan n (aliasEntry done) (bytes (wire.take n))
    let (defs, summaries, main) ← scanBodies scan ns (wire.drop n) (pair :: done)
    return (pair.1::defs, pair.2::summaries, main)

private theorem bodies_from (scan : Bytes → Option α) (sizes : List Nat) (wire : Wire)
    (done : List (Bytes × α)) (valid : ∀ p ∈ done.head?, scan p.1 = some p.2) :
    scanBodies scan sizes wire done = (do
      let (routines, main) ← splitBodies sizes wire (done.head?.map Prod.fst)
      let summaries ← routines.mapM scan
      return (routines, summaries, main)) := by
  induction sizes generalizing wire done with
  | nil => rfl
  | cons n ns ih =>
    by_cases room : n ≤ wire.length
    · let fresh := bytes (wire.take n)
      let chosen := inheritBody n (done.head?.map Prod.fst) fresh
      have entry : scanEntry scan n done.head? fresh = (do
          let b ← chosen
          return (b, ← scan b)) := by
        by_cases zero : n=0
        · cases hp : done.head? with
          | none => simp [chosen,inheritBody,scanEntry,zero,hp]
          | some p => obtain ⟨b,a⟩ := p; simp [chosen,inheritBody,scanEntry,zero,hp,valid _ hp]
        · cases h : scan fresh <;> simp [chosen,inheritBody,scanEntry,zero,h]
      simp only [scanBodies, (alias_previous done).1, splitBodies, room, guard, if_true, bind]
      change ((scanEntry scan n done.head? fresh).bind _) = ((chosen.bind _).bind _)
      rw [entry]
      cases c : chosen with
      | none => rfl
      | some b =>
        cases h : scan b with
        | none =>
          cases r : splitBodies ns (wire.drop n) (some b) with
          | none => simp [bind,h,r]
          | some p => obtain ⟨ds,m⟩ := p; simp [bind,h,r,List.mapM_cons]
        | some a =>
          simp only [bind,Option.bind_some,h,pure]
          rw [ih _ ((b,a) :: done) (by simpa using h)]
          simp only [List.head?_cons]
          cases r : splitBodies ns (wire.drop n) (some b) with
          | none => simp [r,bind]
          | some p =>
            obtain ⟨ds,m⟩ := p
            cases t : ds.mapM scan <;> simp [bind,r,h,List.mapM_cons,t]
    · simp [scanBodies,splitBodies,room,guard,failure]

theorem bodies_eq (scan : Bytes → Option α) (sizes : List Nat) (wire : Wire) :
    scanBodies scan sizes wire = (do
      let (routines, main) ← splitBodies sizes wire
      let summaries ← routines.mapM scan
      return (routines, summaries, main)) :=
  bodies_from scan sizes wire [] (by simp)

def definitions (read : Read) (scan : Bytes → Option α) (n : Nat) (wire : Wire) := do
  let (sizes, body) ← sizes plan read n 0 wire
  scanBodies scan sizes body

/-- C rejects an initial alias as soon as it reads the first length.
Even if a later read would fail, the reference parser cannot accept
this case because the first body has no predecessor. -/
theorem definitions_eq (read : Read) (scan : Bytes → Option α) (n : Nat) (wire : Wire) :
    definitions read scan n wire = (do
      let (sizes, body) ← lengths read n wire
      scanBodies scan sizes body) := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold definitions
    rw [sizes, lengths]
    cases h : read wire with
    | none => rfl
    | some pair =>
      obtain ⟨k, rest⟩ := pair
      simp only [bind, Option.bind_some, reject_eq, later_sizes _ _ _ _ (Nat.lt_succ_self 0)]
      by_cases alias : k = 0
      · cases tail : lengths read n rest with
        | none => simp [alias, guard, failure]
        | some pair =>
          obtain ⟨sizes, body⟩ := pair
          simp [alias, guard, failure, scanBodies, scanEntry, (alias_previous []).1]
      · simp [alias, guard]

end RegScript.ReleaseDirectory
