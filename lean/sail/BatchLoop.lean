import BatchLiteral
import BatchBank

/-! The scan and the value writer join at the same arity reload.
The argument index fits in a byte until the loop exits. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId ReleaseBatch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Loop (code : List Insn) (l : Site) : Prop :=
  ∀ op w, runSegment code op 3 (l.start+39) w =
    .read 1 (op.plus (w 26) 26) fun n =>
      let t := put (put w 10 n) 22 (op.addWord (w 22) 1)
      if t 22 ≥ n then .tail (address (l.start+97)) t else .tail (address (l.start+42)) t

/-- The point before a remaining argument or immediately after the
last one. The descriptor byte is reloaded on every back edge. -/
structure Iteration (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site)
    (v : Registers) (pc d ptr fuel count : Nat) (n : UInt8) (w : Registers) (m : RAM) : Prop where
  live : Active domain v pc d w m
  location : w 26 = ptr
  index : w 22 + count = n.toNat
  arity : readLE m 1 (ptr+26) = n.toNat
  hit : Link.AtPC text domain s fuel (if count = 0 then l.start+97 else l.start+42) w m

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v w : Registers} {pc d p len ptr fuel count take reader : Nat}
  {n : UInt8} {m a : RAM} {bs rest : Bytes} {arg : Arg}

theorem Loop.advance (loop : Loop (loadLinked text 0) l) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (l.start+39) w m)
    (state : Active domain v pc d w m) (whereAt : w 26 = ptr)
    (index : w 22 + (count+1) = n.toNat) (field : Field domain v 1 (ptr+26))
    (arity : readLE m 1 (ptr+26) = n.toNat) :
    ∃ t, Iteration text domain s l v pc d ptr (fuel+3) count n t m := by
  let t := put (put w 10 n.toNat) 22 (rv.addWord (w 22) 1)
  have small := n.toNat_lt
  have inc : t 22 = w 22+1 := by
    change addw (w 22) 1 = _
    unfold addw sx
    split <;> omega
  have fixed : Fixed w t :=
    ((Fixed.refl w).put 10 _ (by decide)).put 22 _ (by decide)
  refine ⟨t, state.move fixed, whereAt, by omega, arity, ?_⟩
  apply hit.then_segment image (k := 3) (by decide)
  have := field.fits
  rw [loop, whereAt, show rv.plus ptr 26 = ptr+26 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load field.mapped arity ?_
  dsimp only
  by_cases zero : count = 0
  · rw [if_pos (by omega : t 22 ≥ n.toNat), if_pos zero]
    exact Link.Reaches.tail _ _ _ _
  · rw [if_neg (by omega : ¬ t 22 ≥ n.toNat), if_neg zero]
    exact Link.Reaches.tail _ _ _ _

/-- Both forms consume the same two words. Literal arguments borrow
a span, while bank arguments bind a cursor with no age access. -/
theorem PairResult.scanArgument {index cursors c : Nat}
    (pair : PairResult text domain s l v index ptr pc d p len fuel a bs)
    (layout : Literal (loadLinked text 0) l take) (leaf : Link.Leaf text take rsTakeBytes)
    (ids : Layout (loadLinked text 0) l) (pop : Pop (loadLinked text 0) l)
    (stack : Mapped domain 176 (base v)) (scan : v 13 = 1)
    (cursor : Cursor (loadLinked text 0) l c) (bindings : Bindings domain v d cursors a)
    (valid : readArg cursors bs = some (arg, rest)) :
    ∃ u b, Active domain v pc d u b ∧ u 22 = index ∧ u 26 = ptr ∧
      Operands domain v d p len b rest ∧ Link.AtPC text domain s (fuel+148) (l.start+39) u b ∧
      ∀ i, (i < v 11+16 ∨ v 11+24 ≤ i) → (i < base v+44 ∨ base v+64 ≤ i) → b i = a i := by
  cases first : u32 bs with
  | none => simp [readArg, first] at valid
  | some firstPair =>
    obtain ⟨source, tail⟩ := firstPair
    cases second : u32 tail with
    | none => simp [readArg, first, second] at valid
    | some secondPair =>
      obtain ⟨size, suffix⟩ := secondPair
      by_cases zero : source = 0
      · subst source
        obtain ⟨eq, result⟩ := pair.literal layout leaf ids pop stack first second
        rw [eq] at valid
        unfold LiteralResult at result
        split at valid
        · rename_i ok
          rw [if_pos ok] at result
          obtain ⟨input, _, _, u, live, idx, desc, hit⟩ := result
          rw [if_neg (by omega : v 13 ≠ 0)] at hit
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj valid)
          exact ⟨u, _, live, idx, desc, input, hit,
            fun i rd sp => subspan_outside _ _ _ _ _ _ i rd (by omega)⟩
        · contradiction
      · obtain ⟨eq, input, length, u, live, idx, desc, sel, hit⟩ :=
          pair.bank layout leaf.toImage stack first zero second
        rw [eq] at valid
        split at valid
        · rename_i ok
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj valid)
          have step := cursor.run leaf.toImage ids pop hit live stack bindings scan sel zero length
          rw [if_pos ok] at step
          obtain ⟨t, active, index, ptr, done⟩ := step
          refine ⟨t, _, active, index.trans idx, ptr.trans desc, input.keep ?_, ?_,
            fun i _ sp => bankWrite_outside _ _ _ _ i (by omega)⟩
          · intro i inside
            have top := live.frame.top
            rw [live.sp] at top
            have := input.sep.reader
            have := input.sep.program
            exact bankWrite_outside _ _ _ _ i (by omega)
          · rw [show fuel+148 = 7+(fuel+120+21) by omega]
            exact done.weaken 7
        · contradiction

structure ArgumentCode (text : List Nat) (l : Site) (reader take : Nat) : Prop where
  ids : Layout (loadLinked text 0) l
  pop : Pop (loadLinked text 0) l
  words : Words (loadLinked text 0) l reader
  uleb : Link.Leaf text reader ulebBytes
  literal : Literal (loadLinked text 0) l take
  span : Link.Leaf text take rsTakeBytes
  loop : Loop (loadLinked text 0) l
  cursor : ∃ c, Cursor (loadLinked text 0) l c

theorem Iteration.argument {cursors : Nat}
    (atArg : Iteration text domain s l v pc d ptr fuel (count+1) n w m)
    (code : ArgumentCode text l reader take) (input : Operands domain v d p len m bs)
    (stack : Mapped domain 176 (base v)) (scan : v 13 = 1)
    (bindings : Bindings domain v d cursors m)
    (field : Field domain v 1 (ptr+26)) (valid : readArg cursors bs = some (arg, rest)) :
    ∃ t b, Iteration text domain s l v pc d ptr (fuel+151) count n t b ∧
      Operands domain v d p len b rest ∧
      ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → b i = m i := by
  have hit := atArg.hit
  rw [if_neg (by omega : count+1 ≠ 0)] at hit
  obtain ⟨a, pair, words⟩ := code.words.run code.uleb code.ids code.pop hit atArg.live input
  obtain ⟨c, cursor⟩ := code.cursor
  have top := atArg.live.frame.top
  rw [atArg.live.sp] at top
  have bank := bindings.keep (a := a) (fun i sp rd => words i rd (by omega))
  obtain ⟨u, b, live, idx, desc, after, reload, changed⟩ :=
    pair.scanArgument code.literal code.span code.ids code.pop stack scan cursor bank valid
  have same : ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → b i = m i := by
    exact fun i away rd => (changed i rd (by omega)).trans (words i rd (by omega))
  obtain ⟨t, next⟩ := code.loop.advance code.span.toImage reload live (desc.trans atArg.location)
    (count := count) (n := n) (by rw [idx]; exact atArg.index) field
    ((field.read same).trans atArg.arity)
  exact ⟨t, b, next, after, same⟩

/-- A successful argument suffix takes at most 151 instructions
per argument, including both ULEB calls, rs_take or rs_cursor, and the back edge. -/
theorem Iteration.arguments {cursors : Nat} {args : List Arg}
    (atArg : Iteration text domain s l v pc d ptr fuel count n w m)
    (code : ArgumentCode text l reader take) (input : Operands domain v d p len m bs)
    (stack : Mapped domain 176 (base v)) (scan : v 13 = 1)
    (bindings : Bindings domain v d cursors m)
    (field : Field domain v 1 (ptr+26))
    (valid : readArgs cursors count bs = some (args, rest)) :
    ∃ t b, Iteration text domain s l v pc d ptr (fuel+151*count) 0 n t b ∧
      Operands domain v d p len b rest ∧
      ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → b i = m i := by
  induction count generalizing fuel w m bs args with
  | zero =>
    simp only [readArgs, Option.some.injEq, Prod.mk.injEq] at valid
    rw [← valid.2]
    exact ⟨w, m, atArg, input, fun _ _ _ => rfl⟩
  | succ count ih =>
    simp only [readArgs, bind, Option.bind_eq_some_iff, Prod.exists] at valid
    obtain ⟨a, tail, first, _, _, others, last⟩ := valid
    cases last
    obtain ⟨u, b, next, data, same⟩ := atArg.argument code input stack scan bindings field first
    obtain ⟨t, z, done, final, kept⟩ := ih next data (bindings.keep same) others
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm fuel _ 151]
    exact ⟨t, z, done, final, fun i sp rd => (kept i sp rd).trans (same i sp rd)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
