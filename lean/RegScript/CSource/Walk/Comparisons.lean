import RegScript.CSource.Walk.Relocation
import RegScript.ReleaseLocations
import RegScript.ReleaseControl
import RegScript.DirectorySpans

/-! The two pointer guards in the deque walk. Interpret just these guards
with the descriptor table represented by the parsed directory. All body
and reader addresses are offsets in a single placement. -/
namespace RegScript.CSource.Walk.ProgramReader.Placement

open RestrictedC.Verifier (Expr Program)
open Clang.Release (batch)
open ReleaseDirectory (Directory Adjacent)

variable {program : Bytes} (a : Placement program) {d : Directory} {cost i : Nat}

/-- Every resolved descriptor, including an alias, supplies a nonempty
reader over the same bytes as the semantic definition scan. -/
theorem routine_span (parsed : ReleaseDirectory.parse program = some (d,cost))
    (selected : i < d.routines.length) :
    ∃ start body, d.starts.2[i]? = some start ∧ d.routines[i]? = some body ∧
      0 < body.length ∧ start + body.length ≤ program.length ∧
      (a.reader start body.length 0).unread a.memory = body := by
  rw [← ReleaseLocations.parse_eq] at parsed
  obtain ⟨⟨p,k⟩,ok,eq⟩ := Option.map_eq_some_iff.mp parsed
  cases eq
  have valid := ReleaseLocations.parse_valid ok
  rw [ReleaseLocations.routine_count] at selected
  let s := p.routines[i]
  have mem : s ∈ p.routines := List.getElem_mem selected
  have found : p.routines[i]? = some s := List.getElem?_eq_getElem selected
  obtain ⟨positive,stop⟩ := valid.routine s mem
  have main := valid.main
  have within : s.start + s.size ≤ program.length := by omega
  refine ⟨s.start,(program.drop s.start).take s.size,?_,?_,?_⟩
  · change (p.routines.map NanoBase.DirectorySpans.Span.start)[i]? = _
    rw [List.getElem?_map,found]; rfl
  · rw [ReleaseLocations.routine_lookup,found]; rfl
  · rw [valid.routine_length mem]
    exact ⟨positive,within,a.unread within 0⟩

private def bodyAddress (a : Placement program) (d : Directory) (i : Nat) : Option Nat := do
  guard (i < 255)
  let start ← d.starts.2[i]?
  guard (start < program.length)
  return a.base + start

private theorem bodyAddress_eq (parsed : ReleaseDirectory.parse program = some (d,cost))
    (selected : i < d.routines.length) :
    ∃ start, d.starts.2[i]? = some start ∧ a.bodyAddress d i = some (a.base + start) := by
  have facts := NanoBase.DirectorySpans.facts parsed
  have bound := Nat.lt_of_lt_of_le selected facts.routines
  have h : i < d.starts.2.length := facts.starts.symm ▸ selected
  have found := List.getElem?_eq_getElem h
  exact ⟨_,found,by simp [bodyAddress,guard,bound,found,facts.start _ _ found]⟩

private def visit (a : Placement program) (d : Directory) (definition : Bool)
    (r : Reader) (id : Nat) : Program → Option Bool
  | ⟨"rs_batch_visit",_,_,_,.block xs⟩ => do
    let .doLoop (.block ys) _ ← xs[5]? | none
    let .branch (.op "&&" "int"
      (.convert .integral "int" (.load (.arrow "definition" "_Bool" (.load (.param "s" "WalkState *")))))
      (.op ">=" "int"
        (.convert .unqual "const uint8_t *" (.dot "data" "const uint8_t *const"
          (.arrow "body" "const RsSpan" (.load (.var "def" "const DequeRoutine *")))))
        (.call "const uint8_t *" (.convert .function "const uint8_t *(*)(Reader *, size_t)"
          (.fn "rs_reader_at" "const uint8_t *(Reader *, size_t)"))
          [.load (.var "r" "Reader *"), .convert .integral "size_t" (.num 0 "int")])))
      (.ret (.convert .integral "Outcome" (.enumVal "SUCCESS_MARKER"))) .absent ← ys[8]? | none
    if !definition then return false
    let target ← a.bodyAddress d id
    let caller ← address a.memory r 0
    return decide (caller ≤ target)
  | _ => none

def marker (a : Placement program) (d : Directory) (definition : Bool) (start len pos id : Nat) :=
  a.visit d definition (a.reader start len pos) id batch[2].program

/-- The definition guard compares the reader origin, even after the
operands have advanced the cursor. Outside definitions it short circuits. -/
theorem marker_eq (parsed : ReleaseDirectory.parse program = some (d,cost))
    (selected : i < d.routines.length) {start len pos : Nat} (within : start + len ≤ program.length)
    (cursor : pos ≤ len) (definition : Bool) :
    a.marker d definition start len pos i =
      some (ReleaseControl.callMarker d (if definition then some start else none) i) := by
  cases definition with
  | false => rfl
  | true =>
    obtain ⟨target,found,atTarget⟩ := a.bodyAddress_eq parsed selected
    change (do
      let dest ← a.bodyAddress d i
      let caller ← address a.memory (a.reader start len pos) 0
      return decide (caller ≤ dest)) = _
    simp [atTarget,(address_eq (a.live within cursor) rfl (Nat.zero_le _)).1,
      ReleaseControl.callMarker,found]

private def indexed (a : Placement program) (d : Directory) (i : Nat) : Expr → Option Nat
  | .load (.dot "data" "const uint8_t *" (.dot "body" "RsSpan" (.index "DequeRoutine"
      (.convert .array "DequeRoutine *" (.var "defs" "DequeRoutine[255]")) index))) =>
    match index with
    | .load (.var "i" "unsigned int") => a.bodyAddress d i
    | .op "-" "unsigned int" (.load (.var "i" "unsigned int"))
        (.convert .integral "unsigned int" (.num 1 "int")) => a.bodyAddress d (i-1)
    | _ => none
  | _ => none

private def reuse (a : Placement program) (d : Directory) (i : Nat) : Program → Option Bool
  | ⟨"run_deque_program",_,_,_,.block xs⟩ => do
    let .forLoop _ _ _ (.block (.branch (.op "&&" "int" (.load (.var "i" "unsigned int"))
      (.op "==" "int" left right)) _ _ :: _)) ← xs[7]? | none
    if i = 0 then return false
    return decide ((← a.indexed d i left) = (← a.indexed d i right))
  | _ => none

def aliasGuard (a : Placement program) (d : Directory) (i : Nat) :=
  a.reuse d i batch[7].program

theorem alias_first (d : Directory) : a.aliasGuard d 0 = some false := by rfl

private theorem adjacent_rows {xs : List (Nat × Bytes)} {prev x y}
    (ok : Adjacent prev xs) (left : xs[i]? = some x) (right : xs[i+1]? = some y)
    (same : x.1 = y.1) : x = y := by
  induction i generalizing prev xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons u xs =>
      cases xs with
      | nil => contradiction
      | cons v xs =>
        cases left; cases right
        exact ok.2.1 _ rfl same
  | succ i ih =>
    cases xs with
    | nil => contradiction
    | cons u xs => exact ih ok.2 left right

/-- A successful equality test permits reuse of exactly the same scan
input. The two descriptors may still have different signatures. -/
theorem alias_eq (parsed : ReleaseDirectory.parse program = some (d,cost))
    (selected : i+1 < d.routines.length) :
    let rows := d.starts.2.zip d.routines
    a.aliasGuard d (i+1) = some (decide (rows[i+1]? = rows[i]?)) := by
  have prior := Nat.lt_trans (Nat.lt_succ_self i) selected
  obtain ⟨x,hx,atX⟩ := a.bodyAddress_eq parsed prior
  obtain ⟨y,hy,atY⟩ := a.bodyAddress_eq parsed selected
  let rows := d.starts.2.zip d.routines
  have left : rows[i]? = some (x,d.routines[i]) := by
    simp [rows,List.zip,List.getElem?_zipWith,hx,List.getElem?_eq_getElem prior]
  have right : rows[i+1]? = some (y,d.routines[i+1]) := by
    simp [rows,List.zip,List.getElem?_zipWith,hy,List.getElem?_eq_getElem selected]
  have eq : rows[i+1]? = rows[i]? ↔ y = x := by
    rw [left,right,Option.some.injEq]
    exact ⟨fun h => congrArg Prod.fst h,
      fun h => (adjacent_rows (ReleaseDirectory.parsed_adjacent parsed) left right h.symm).symm⟩
  change (do
    let current ← a.bodyAddress d (i+1)
    let previous ← a.bodyAddress d i
    return decide (current = previous)) = some (decide (rows[i+1]? = rows[i]?))
  simp [atX,atY,eq]

end RegScript.CSource.Walk.ProgramReader.Placement
