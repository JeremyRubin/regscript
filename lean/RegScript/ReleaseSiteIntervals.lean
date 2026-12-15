import RegScript.ReleaseSiteFocus

namespace RegScript.ReleaseSite
open ReleaseControl

theorem item_parts {d : Directory} {n h tail val} (ok : readItem d n h tail = some val) :
    val.physical.partitions tail :=
  ReleaseRange.partition d false _ _ _ _ (read_physical ok)

theorem op_span {d : Directory} {n h tail a args rest}
    (read : readItem d n h tail = some (.op a args rest)) :
    tail = args ++ rest := item_parts read

theorem loop_span {d : Directory} {n h tail count body rest}
    (read : readItem d n h tail = some (.loop count body rest)) :
    tail.length = 2+body.length+rest.length := by
  obtain ⟨pre,sz,eq⟩ := item_parts read
  simp [eq,sz,Nat.add_assoc]

theorem branch_span {d : Directory} {n h tail c w yes no rest}
    (read : readItem d n h tail = some (.branch c w yes no rest)) :
    w > 0 ∧ 1+tail.length = w+yes.length+no.length+rest.length := by
  obtain ⟨pre,sz,eq⟩ := item_parts read
  simp only [eq,List.length_append]
  omega

/-- Every focused node lies in its immutable input interval. Its target
cannot belong to the preceding or following sibling range. -/
theorem Shape.focus_inside {d : Directory} {depth pc bs code t ords}
    (shape : Shape d depth pc bs code) (focus : Focus t ords code) :
    pc ≤ t ∧ t < pc+bs.length := by
  induction shape generalizing t ords with
  | nil => cases focus
  | op read suffix ih =>
    have span := congrArg List.length (op_span read)
    simp only [List.length_append] at span
    simp only [List.length_cons]
    cases focus with
    | here => omega
    | tail _ located => have inside := ih located; omega
  | branch read room left right suffix il ir is =>
    have geo := branch_span read
    simp only [List.length_cons]
    cases focus with
    | left _ _ _ found => have inside := il found; omega
    | right _ _ _ found => have inside := ir found; omega
    | tail _ found => have inside := is found; omega
  | loop read room child suffix ih is =>
    have geo := loop_span read
    simp only [List.length_cons]
    cases focus with
    | loop _ _ _ _ found => have inside := ih found; omega
    | tail _ found => have inside := is found; omega

/-- Only the unique path to the physically executed atom needs a live
ordinal. All sibling ranges lie outside the requested offset. -/
def Region (t pc : Nat) (bs : Bytes) (ords : List Nat) (xs : List Instr) :=
  (t < pc ∨ pc+bs.length ≤ t) ∨ Focus t ords xs

theorem opRegion {d : Directory} {depth : Depth} {pc h tail a args rest xs t active}
    (read : readItem d depth.loops h tail = some (.op a args rest))
    (at_ : Region t pc (h::tail) active (.atom pc a::xs)) :
    Region t (pc+1+args.length) rest active xs := by
  have geom := congrArg List.length (op_span read)
  simp only [List.length_append] at geom
  rcases at_ with ex | f
  · left; simp only [List.length_cons] at ex; omega
  · cases f with
    | here => exact .inl (.inl (by omega))
    | tail _ rest => exact .inr rest

theorem branchRegions {d : Directory} {depth : Depth} {pc h tail c n yes no rest ys ns xs t active}
    (read : readItem d depth.loops h tail = some (.branch c n yes no rest))
    (left : Shape d {depth with branches := depth.branches+1} (pc+n) yes ys)
    (right : Shape d {depth with branches := depth.branches+1} (pc+n+yes.length) no ns)
    (suffix : Shape d depth (pc+n+yes.length+no.length) rest xs)
    (at_ : Region t pc (h::tail) active (.branch c ys ns::xs)) :
    Region t (pc+n) yes active ys ∧ Region t (pc+n+yes.length) no active ns ∧
      Region t (pc+n+yes.length+no.length) rest active xs := by
  have geom := branch_span read
  rcases at_ with ex | f
  · simp only [List.length_cons] at ex
    exact ⟨.inl (by omega),.inl (by omega),.inl (by omega)⟩
  · cases f with
    | left _ _ _ found =>
      have inside := left.focus_inside found
      exact ⟨.inr found,.inl (by omega),.inl (by omega)⟩
    | right _ _ _ found =>
      have inside := right.focus_inside found
      exact ⟨.inl (by omega),.inr found,.inl (by omega)⟩
    | tail _ found =>
      have inside := suffix.focus_inside found
      exact ⟨.inl (by omega),.inl (by omega),.inr found⟩

theorem loopRegions {d : Directory} {depth : Depth} {pc h tail count body rest inner xs t active}
    (read : readItem d depth.loops h tail = some (.loop count body rest))
    (child : Shape d {depth with loops := depth.loops+1} (pc+3) body inner)
    (suffix : Shape d depth (pc+3+body.length) rest xs)
    (at_ : Region t pc (h::tail) active (.loop count body.length inner::xs)) :
    Region t (pc+3) body active.tail inner ∧ Region t (pc+3+body.length) rest active xs ∧
      (pc+3 ≤ t ∧ t < pc+3+body.length → ∃ n, active.head? = some n) := by
  have geom := loop_span read
  rcases at_ with ex | f
  · simp only [List.length_cons] at ex
    exact ⟨.inl (by omega),.inl (by omega),by intro hit; omega⟩
  · cases f with
    | loop _ _ _ ord found =>
      have inside := child.focus_inside found
      exact ⟨.inr found,.inl (by omega),fun _ => ⟨ord,rfl⟩⟩
    | tail _ found =>
      have inside := suffix.focus_inside found
      exact ⟨.inl (by omega),.inr found,by intro hit; omega⟩

end RegScript.ReleaseSite
