import RegScript.Sha256Core

namespace RegScript.Sha256Core

/-- A monomorphic structure lets the native compiler keep eight UInt32
fields unboxed between rounds. The round formula is shared with the
symbolic circuit builder. -/
private structure Words where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

@[macro_inline] private def box (s : State UInt32) : Words := ⟨s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.h⟩
@[macro_inline] private def unbox (s : Words) : State UInt32 := ⟨s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.h⟩

@[macro_inline] private def wordRound (ops : Ops UInt32) (s : Array UInt32 × Words) (i : Nat) :=
  let (w, next) := round ops (s.1, unbox s.2) i
  (w, box next)

@[macro_inline] def wordBlock (ops : Ops UInt32) (initial : State UInt32) (words : Array UInt32) : State UInt32 :=
  let s := ((List.range 64).foldl (wordRound ops) (words,box initial)).2
  ⟨ops.add initial.a s.a, ops.add initial.b s.b, ops.add initial.c s.c, ops.add initial.d s.d,
   ops.add initial.e s.e, ops.add initial.f s.f, ops.add initial.g s.g, ops.add initial.h s.h⟩

theorem wordBlock_eq (ops : Ops UInt32) (initial : State UInt32) (words : Array UInt32) :
    wordBlock ops initial words = block ops initial words := by
  have loop (indices : List Nat) (p : Array UInt32 × State UInt32) :
      indices.foldl (wordRound ops) (p.1, box p.2) =
        (fun q : Array UInt32 × State UInt32 => (q.1,box q.2)) (indices.foldl (round ops) p) := by
    induction indices generalizing p with
    | nil => rfl
    | cons i is ih => exact ih (round ops p i)
  unfold wordBlock block
  rw [loop (List.range 64) (words,initial)]
  rfl

end RegScript.Sha256Core
