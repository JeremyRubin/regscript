import RegScript.Nano.Directory.Spans

/-! Retain the original byte positions while admitting a declared directory.
P2 page numbers count from the beginning of the decoded program. -/
namespace RegScript.ReleaseLocations
open ReleaseDirectory NanoBase.DirectorySpans

def parse (program : Bytes) : Option (Plan × Nat) :=
  NanoBase.DirectorySpans.parse (program.map UInt8.toFin)

def directory (program : Bytes) (p : Plan) : Directory :=
  p.materialize (program.map UInt8.toFin)

/-- Erasing the spans recovers ordinary parsing, including failure and cost. -/
theorem parse_eq (program : Bytes) :
    (parse program).map (fun (p,c) => (directory program p,c)) = ReleaseDirectory.parse program :=
  NanoBase.DirectorySpans.parse_eq _

private theorem slice (program : Bytes) (s : Span) :
    s.bytes (program.map UInt8.toFin) = (program.drop s.start).take s.size := by
  simp [Span.bytes, bytes, List.map_take, List.map_drop, Function.comp_def]

theorem routine_count (program : Bytes) (p : Plan) :
    (directory program p).routines.length = p.routines.length := by
  simp [directory, Plan.materialize]

theorem routine_lookup (program : Bytes) (p : Plan) (id : Nat) :
    (directory program p).routines[id]? =
      p.routines[id]?.map (fun s => (program.drop s.start).take s.size) := by
  simp only [directory, Plan.materialize, List.getElem?_map, slice]

private theorem lookup_mapM {scan : σ → Option α} {bodies : List σ} {defs : List α}
    (ok : bodies.mapM scan = some defs) (id : Nat) : defs[id]? = bodies[id]?.bind scan := by
  induction bodies generalizing defs id with
  | nil => cases ok; simp
  | cons body bodies ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨x, read, xs, tail, last⟩ := ok
    cases last
    cases id with
    | zero => exact read.symm
    | succ id => exact ih tail id

/-- A call into a successfully scanned directory executes the span at that
same index, including when several indices alias one body. -/
theorem scanned_lookup {program : Bytes} {p : Plan} {scan : Bytes → Option α} {defs : List α}
    (ok : (directory program p).routines.mapM scan = some defs) (id : Nat) :
    defs[id]? = p.routines[id]?.bind (fun s => scan ((program.drop s.start).take s.size)) := by
  rw [lookup_mapM ok, routine_lookup]
  cases p.routines[id]? <;> rfl

/-- Scanning a positioned definition keeps the same absolute base
as the resolved span, including aliases with distinct signatures. -/
theorem located_lookup {program : Bytes} {p : Plan} {scan : Nat × Bytes → Option α} {defs : List α}
    (ok : ((directory program p).starts.2.zip (directory program p).routines).mapM scan =
      some defs) (id : Nat) :
    defs[id]? = p.routines[id]?.bind fun s =>
      scan (s.start,(program.drop s.start).take s.size) := by
  rw [lookup_mapM ok]
  simp only [directory,Plan.materialize,List.zip_map',List.getElem?_map,slice]
  cases p.routines[id]? <;> rfl

/-- A zero size leaves the cursor unchanged and reuses both the address
and the length of the previous resolved span. -/
theorem alias (limit pos : Nat) (sizes : List Nat) (prev : Span) (fits : pos ≤ limit) :
    split limit pos (0 :: sizes) (some prev) =
      (split limit pos sizes (some prev)).map
        (fun (rest,main) => (prev :: rest, main)) := by
  rw [split]
  simp [inheritBody, guard, fits]
  cases split limit pos sizes (some prev) <;> rfl

private theorem partition {limit pos : Nat} {sizes : List Nat} {prev : Option Span}
    {spans : List Span} {main : Span} (fits : pos ≤ limit)
    (last : ∀ s ∈ prev, 0 < s.size ∧ s.start + s.size = pos)
    (ok : split limit pos sizes prev = some (spans, main)) :
    pos ≤ main.start ∧ main.start + main.size = limit ∧
      ∀ s ∈ spans, 0 < s.size ∧ s.start + s.size ≤ main.start := by
  induction sizes generalizing pos prev spans with
  | nil =>
    cases ok
    simp [Nat.add_sub_of_le fits]
  | cons n sizes ih =>
    simp only [split, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨_, allowed, s, selected, ⟨ss, m⟩, tail, done⟩ := ok
    cases done
    have bound : pos + n ≤ limit := by
      unfold guard at allowed
      split at allowed <;> first | assumption | contradiction
    have ends : 0 < s.size ∧ s.start + s.size = pos+n := by
      unfold inheritBody at selected
      split at selected
      · rename_i z
        subst n
        exact last s selected
      · cases selected
        exact ⟨by dsimp only; omega, rfl⟩
    obtain ⟨le, finish, rest⟩ := ih bound (by simpa using ends) tail
    refine ⟨by omega, finish, ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨ends.1, ends.2.symm ▸ le⟩, rest⟩

structure Valid (program : Bytes) (p : Plan) : Prop where
  main : p.main.start + p.main.size = program.length
  routine : ∀ s ∈ p.routines, 0 < s.size ∧ s.start + s.size ≤ p.main.start

theorem parse_valid {program : Bytes} {p : Plan} {cost : Nat}
    (ok : parse program = some (p,cost)) : Valid program p := by
  simp only [parse, NanoBase.DirectorySpans.parse, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, _, _, _, _, _, _, ⟨rs, m⟩, parts, done⟩ := ok
  cases done
  obtain ⟨_, endAt, within⟩ := partition (Nat.sub_le ..) (by simp) parts
  exact ⟨by simpa using endAt, within⟩

theorem Valid.main_eq {program : Bytes} {p : Plan} (valid : Valid program p) :
    (directory program p).main = program.drop p.main.start ∧
      program.length - (directory program p).main.length = p.main.start := by
  have := valid.main
  simp only [directory, Plan.materialize, slice, List.take_of_length_le
    (by rw [List.length_drop]; omega : (program.drop p.main.start).length ≤ p.main.size),
    List.length_drop, true_and]
  omega

theorem Valid.routine_length {program : Bytes} {p : Plan} (valid : Valid program p)
    {s : Span} (mem : s ∈ p.routines) :
    ((program.drop s.start).take s.size).length = s.size := by
  have := valid.main
  have := (valid.routine s mem).2
  rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]

end RegScript.ReleaseLocations
