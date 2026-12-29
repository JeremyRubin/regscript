import RegScript.Nano.Symbolic.WordValidation

namespace RegScript.NanoBase.WordSchedule.Tree
open Std.Tactic.BVDecide

/-- Postorder emission. Proofs track the result index and the preservation
of earlier rows when the right child is appended. -/
structure Code (x : Node) where
  emit : Array Row → Array Row
  count : Unit → Nat
  remaining : Nat → Nat
  subtract : ∀ n, remaining n = n - count ()
  correct : ∀ (rs : Array Row) (ns : Array Node), rs.foldlM step #[] = some ns →
    ns.size = rs.size →
    ∃ out, (emit rs).foldlM step #[] = some out ∧
      out.size = (emit rs).size ∧ (emit rs).size = rs.size + count () ∧
      out[(emit rs).size - 1]? = some x ∧
      ∀ i, i < ns.size → out[i]? = ns[i]?

private theorem push {rs : Array Row} {ns : Array Node} {r : Row} {x : Node}
    (ok : rs.foldlM step #[] = some ns) (dec : decodeRow ns r = some x) :
    (rs.push r).foldlM step #[] = some (ns.push x) := by
  simp [ok, step, dec]

def atom (r : Row) (dec : ∀ ns, decodeRow ns r = some x) : Code x where
  emit rs := rs.push r
  count _ := 1
  remaining n := n-1
  subtract _ := rfl
  correct rs ns ok sz := by
    refine ⟨_, push ok (dec ns), ?_, ?_, ?_, ?_⟩
    · simp [sz]
    · simp
    · rw [Array.getElem?_push, if_pos (by simp [sz])]
    · intro i lt
      simp [Array.getElem?_push, Nat.ne_of_lt lt]

def unary (a : Unit → Code x) (r : Nat → Row)
    (dec : ∀ ns : Array Node, ∀ i : Nat, ns[i]? = some x → decodeRow ns (r i) = some y) :
    Code y where
  emit rs := let t := (a ()).emit rs; t.push (r (t.size-1))
  count _ := (a ()).count () + 1
  remaining n := if n = 0 then 0 else (a ()).remaining (n-1)
  subtract n := by simp only [(a ()).subtract]; split <;> omega
  correct rs ns ok sz := by
    obtain ⟨t, ht, st, ct, v, keep⟩ := (a ()).correct rs ns ok sz
    refine ⟨_, push ht (dec t _ v), ?_, ?_, ?_, ?_⟩
    · simp [st]
    · simp only [Array.size_push]; omega
    · rw [Array.getElem?_push, if_pos (by simp [st])]
    · intro i lt
      rw [Array.getElem?_push, if_neg (by omega), keep i lt]

def binary (a : Unit → Code x) (b : Unit → Code y) (r : Nat → Nat → Row)
    (dec : ∀ ns : Array Node, ∀ i j : Nat, ns[i]? = some x → ns[j]? = some y →
      decodeRow ns (r i j) = some z) : Code z where
  emit rs :=
    let s := (a ()).emit rs
    let t := (b ()).emit s
    t.push (r (s.size-1) (t.size-1))
  count _ := (a ()).count () + (b ()).count () + 1
  remaining n :=
    if n = 0 then 0 else
      let k := (a ()).remaining (n-1)
      if k = 0 then 0 else (b ()).remaining k
  subtract n := by
    simp only [(a ()).subtract, (b ()).subtract]
    split
    · omega
    · split <;> omega
  correct rs ns ok sz := by
    obtain ⟨s, hs, ss, cs, v, ks⟩ := (a ()).correct rs ns ok sz
    obtain ⟨t, ht, st, ct, w, kt⟩ := (b ()).correct _ s hs ss
    have lt := Array.getElem?_eq_some_iff.mp v |>.choose
    refine ⟨_, push ht (dec t _ _ ((kt _ lt).trans v) w), ?_, ?_, ?_, ?_⟩
    · simp [st]
    · simp only [Array.size_push]; omega
    · rw [Array.getElem?_push, if_pos (by simp [st])]
    · intro i hi
      rw [Array.getElem?_push, if_neg (by omega), kt i (by omega), ks i hi]

end RegScript.NanoBase.WordSchedule.Tree
