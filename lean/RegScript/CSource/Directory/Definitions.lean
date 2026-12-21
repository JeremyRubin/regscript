import RegScript.CSource.Memory.Payload
import RegScript.ReleaseDirectory
import RegScript.CSource.Directory.Lengths

namespace RegScript.ReleaseDirectory

open CSource CSource.DequeRoutines

/-- Completed descriptors are kept newest first. A load from
defs[i - k] therefore reads offset k - 1 in the completed prefix.
`alias_safe` rules out underflow and reads of unwritten entries. -/
def aliasEntry (done : List (Bytes × α)) := done[plan.lookback - 1]?

theorem alias_previous (done : List (Bytes × α)) :
    aliasEntry done = done.head? ∧
    aliasEntry done = done.reverse[done.length - plan.lookback]? := by
  have h : aliasEntry done = done.head? := by
    rw [aliasEntry,lookback_eq]
    exact List.head?_eq_getElem?.symm
  rw [h,lookback_eq]
  exact ⟨rfl, by rw [← List.length_reverse (as := done), ← List.getLast?_eq_getElem?,
    List.getLast?_reverse]⟩

/-- A zero length copies a completed descriptor, including its summary.
Only a fresh body takes bytes from the program and calls the scanner. -/
private def scanEntry (scan : Bytes → Option α) (n : Nat) (prev : Option (Bytes × α))
    (memory : Bytes) (r : Reader) : Option ((Bytes × α) × Reader) := do
  if n = 0 then return (← prev,r)
  let (fresh,next) ← Reader.payload r memory n
  return ((fresh,← scan fresh),next)

def scanBodies (scan : Bytes → Option α) (memory : Bytes) (sizes : List Nat)
    (r : Reader) (done : List (Bytes × α) := []) : Option (List Bytes × List α × Bytes) := do
  match sizes with
  | [] =>
    let (main,_) ← Reader.payload r memory (memory.length - r.pos)
    return ([],[],main)
  | n::ns =>
    let (pair,next) ← scanEntry scan n (aliasEntry done) memory r
    let (defs,summaries,main) ← scanBodies scan memory ns next (pair :: done)
    return (pair.1::defs,pair.2::summaries,main)

private theorem bytes_wire (r : Reader) (memory : Bytes) :
    bytes (r.wire memory) = r.unread memory := by
  simp [bytes,Reader.wire,List.map_map,Function.comp_def]

private theorem entry_eq {memory : Bytes} {r : Reader} (live : r.Live memory memory.length)
    (scan : Bytes → Option α) (n : Nat) (prev : Option (Bytes × α))
    (valid : ∀ p ∈ prev, scan p.1 = some p.2) :
    scanEntry scan n prev memory r = (do
      guard (n ≤ (r.wire memory).length)
      let b ← inheritBody n (prev.map Prod.fst) (bytes ((r.wire memory).take n))
      return ((b,← scan b),r.skip n)) := by
  have prefixBytes : bytes ((r.wire memory).take n) = (r.unread memory).take n := by
    rw [← bytes_wire r memory]
    simp [bytes]
  have len : (r.wire memory).length = (r.unread memory).length := by simp [Reader.wire]
  rw [prefixBytes,len]
  by_cases zero : n = 0
  · subst n
    cases h : prev with
    | none => simp [scanEntry,inheritBody,guard]
    | some pair =>
      obtain ⟨b,a⟩ := pair
      simp [scanEntry,inheritBody,guard,valid _ h,Reader.skip]
  · by_cases room : n ≤ (r.unread memory).length
    · simp [scanEntry,inheritBody,zero,Reader.payload_step live,room,guard]
    · simp [scanEntry,zero,Reader.payload_step live,room,guard,failure]

private theorem bodies_from (scan : Bytes → Option α) {memory : Bytes} (sizes : List Nat)
    {r : Reader} (live : r.Live memory memory.length) (span : r.toSpan = (Reader.start memory).toSpan)
    (done : List (Bytes × α)) (valid : ∀ p ∈ done.head?, scan p.1 = some p.2) :
    scanBodies scan memory sizes r done = (do
      let (routines, main) ← splitBodies sizes (r.wire memory) (done.head?.map Prod.fst)
      let summaries ← routines.mapM scan
      return (routines, summaries, main)) := by
  induction sizes generalizing r done with
  | nil =>
    have len : memory.length - r.pos = (r.unread memory).length := by
      rw [Reader.unread_length live,span]
      rfl
    simp [scanBodies,len,Reader.payload_step live,splitBodies,bytes_wire]
  | cons n ns ih =>
    rw [scanBodies,(alias_previous done).1,entry_eq live scan n _ valid,splitBodies]
    by_cases room : n ≤ (r.wire memory).length
    · have fits : n ≤ r.len - r.pos := by
        simpa [Reader.wire,Reader.unread_length live] using room
      have next : (r.skip n).wire memory = (r.wire memory).drop n := by
        rw [Reader.wire,Reader.unread_skip,List.map_drop]; rfl
      simp only [room,guard,if_true,pure,bind,Option.bind_some,Option.bind_assoc]
      cases c : inheritBody n (done.head?.map Prod.fst) (bytes ((r.wire memory).take n)) with
      | none => rfl
      | some b =>
        cases h : scan b with
        | none =>
          cases rest : splitBodies ns ((r.wire memory).drop n) (some b) with
          | none => simp [h,rest]
          | some p => obtain ⟨ds,m⟩ := p; simp [h,rest,List.mapM_cons]
        | some a =>
          simp only [Option.bind_some,h]
          rw [ih (Reader.skip_live live fits) span ((b,a) :: done) (by simpa using h), next]
          simp only [List.head?_cons,Option.map_some]
          cases rest : splitBodies ns ((r.wire memory).drop n) (some b) with
          | none => simp [bind]
          | some p =>
            obtain ⟨ds,m⟩ := p
            cases t : ds.mapM scan <;> simp [bind,h,List.mapM_cons,t]
    · simp [room,guard,failure]

def definitions (scan : Bytes → Option α) (memory : Bytes) (n : Nat) (r : Reader) := do
  let (ns,body) ← sizes plan (Reader.word? memory) n 0 r
  let (routines,summaries,main) ← scanBodies scan memory ns body
  return (routines,summaries,main,positions (memory.length-(body.wire memory).length) ns)

/-- C rejects an initial alias as soon as it reads the first length.
Even if a later read would fail, the reference parser cannot accept
this case because the first body has no predecessor. -/
theorem definitions_eq (scan : Bytes → Option α) (n : Nat) {memory : Bytes} {r : Reader}
    (live : r.Live memory memory.length) (span : r.toSpan = (Reader.start memory).toSpan) :
    definitions scan memory n r = (do
      let (ns,body) ← lengths Header.readU32 n (r.wire memory)
      let (routines,main) ← splitBodies ns body
      let summaries ← routines.mapM scan
      return (routines,summaries,main,positions (memory.length-body.length) ns)) := by
  let finish := fun (p : List Nat × Wire) => do
    let (routines,main) ← splitBodies p.1 p.2
    let summaries ← routines.mapM scan
    return (routines,summaries,main,positions (memory.length-p.2.length) p.1)
  unfold definitions
  refine (sizes_bind live n 0 (g := finish) (fun ns next h same => by
    dsimp only [finish]
    rw [bodies_from scan ns h (same.trans span) [] (by simp)]
    simp only [bind,Option.bind_assoc,pure,Option.bind_some,List.head?_nil,Option.map_none])).trans ?_
  generalize r.wire memory = wire
  cases n with
  | zero => rfl
  | succ n =>
    rw [sizes,lengths]
    cases h : Header.readU32 wire with
    | none => rfl
    | some pair =>
      obtain ⟨k,rest⟩ := pair
      simp only [bind,Option.bind_some,reject_eq,later_sizes _ _ _ _ (Nat.lt_succ_self 0)]
      by_cases alias : k = 0
      · cases tail : lengths Header.readU32 n rest with
        | none => simp [alias,guard,failure]
        | some pair =>
          obtain ⟨ns,body⟩ := pair
          simp [alias,guard,failure,splitBodies,inheritBody]
      · simp [alias,guard,finish]

end RegScript.ReleaseDirectory
