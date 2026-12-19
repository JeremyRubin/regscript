import RegScript.ReleaseDirectory
import RegScript.BatchPrograms

namespace RegScript.ReleaseDirectory

open RestrictedC.Verifier.Batch (directory DirectoryRules)

/-- The C alias copies the complete descriptor at i - 1. The cached
pair carries both the span and the scan result of exactly this entry. -/
theorem alias_previous (done : List (Bytes × α)) :
    done[done.length - directory.lookback]? = done.getLast? :=
  List.getLast?_eq_getElem?.symm

/-- Physical loop for taking a span immediately followed by scanning that
definition. This preserves the caller's exact remaining span at each step. -/
private def scanEntry (scan : Bytes → Option α) (n : Nat) (prev : Option (Bytes × α)) (fresh : Bytes) :=
  if n = 0 then prev else (scan fresh).map (fun a => (fresh,a))

def scanBodies (scan : Bytes → Option α) (sizes : List Nat) (wire : Wire)
    (previous : Option (Bytes × α) := none) : Option (List Bytes × List α × Bytes) := do
  match sizes with
  | [] => return ([], [], bytes wire)
  | n::ns =>
    guard (n ≤ wire.length)
    let pair ← scanEntry scan n previous (bytes (wire.take n))
    let (defs, summaries, main) ← scanBodies scan ns (wire.drop n) (some pair)
    return (pair.1::defs, pair.2::summaries, main)

theorem bodies_eq (scan : Bytes → Option α) (sizes : List Nat) (wire : Wire)
    (prev : Option (Bytes × α) := none) (valid : ∀ p ∈ prev, scan p.1 = some p.2 := by simp) :
    scanBodies scan sizes wire prev = (do
      let (routines, main) ← splitBodies sizes wire (prev.map Prod.fst)
      let summaries ← routines.mapM scan
      return (routines, summaries, main)) := by
  induction sizes generalizing wire prev with
  | nil => rfl
  | cons n ns ih =>
    by_cases room : n ≤ wire.length
    · let fresh := bytes (wire.take n)
      let chosen := inheritBody n (prev.map Prod.fst) fresh
      have entry : scanEntry scan n prev fresh = (do
          let b ← chosen
          return (b, ← scan b)) := by
        by_cases zero : n=0
        · cases prev with
          | none => simp [chosen,inheritBody,scanEntry,zero]
          | some p => obtain ⟨b,a⟩ := p; simp [chosen,inheritBody,scanEntry,zero,valid _ rfl]
        · cases h : scan fresh <;> simp [chosen,inheritBody,scanEntry,zero,h]
      simp only [scanBodies, splitBodies, room, guard, if_true, bind]
      change ((scanEntry scan n prev fresh).bind _) = ((chosen.bind _).bind _)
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
          rw [ih _ (some (b,a)) (by simpa using h)]
          cases r : splitBodies ns (wire.drop n) (some b) with
          | none => simp [r,bind]
          | some p =>
            obtain ⟨ds,m⟩ := p
            cases t : ds.mapM scan <;> simp [bind,r,h,List.mapM_cons,t]
    · simp [scanBodies,splitBodies,room,guard,failure]

private theorem later_sizes (read : Read) (n index : Nat) (wire : Wire) (later : directory.first < index) :
    directory.sizes read n index wire = lengths read n wire := by
  induction n generalizing index wire with
  | zero => rfl
  | succ n ih =>
    simp [DirectoryRules.sizes, lengths, guard, Nat.ne_of_gt later, ih _ _ (Nat.lt_succ_of_lt later)]

def definitions (read : Read) (scan : Bytes → Option α) (n : Nat) (wire : Wire) := do
  let (sizes, body) ← directory.sizes read n directory.first wire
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
    rw [DirectoryRules.sizes, lengths]
    cases h : read wire with
    | none => rfl
    | some pair =>
      obtain ⟨k, rest⟩ := pair
      simp only [bind, Option.bind_some, later_sizes _ _ _ _ (Nat.lt_succ_self directory.first)]
      by_cases alias : k = 0
      · cases tail : lengths read n rest with
        | none => simp [alias, guard, failure]
        | some pair =>
          obtain ⟨sizes, body⟩ := pair
          simp [alias, guard, failure, scanBodies, scanEntry]
      · simp [alias, guard]

end RegScript.ReleaseDirectory
