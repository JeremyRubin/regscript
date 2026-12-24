import BatchSpan

/-! Literal arguments either fail at the length guard or the reader,
advance the scan, or reach the argument debit with a borrowed span. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier ReleaseBatch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v w : Registers} {pc d p len fuel take n : Nat} {m : RAM} {bs : Bytes}

private theorem pad {dest : Nat} (hit : Link.AtPC text domain s fuel dest w m)
    (extra : Nat) : Link.AtPC text domain s (fuel+extra) dest w m :=
  Nat.add_comm extra fuel ▸ hit.weaken extra

/-- Scan mode shares a status test with the value writer. Execution
uses that test only on failure. Both failures go to the same epilogue. -/
theorem Literal.route (layout : Literal (loadLinked text 0) l take) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (l.start+77) w m) (scan : w 19 = v 13) :
    Link.AtPC text domain s (fuel+3)
      (if w 10 = 0 then l.reject else if v 13 = 0 then l.start+79 else l.start+39) w m := by
  by_cases run : v 13 = 0
  · have mode := layout.mode w
    rw [scan, if_neg (fun live => live run)] at mode
    have next := hit.then_tail image (by decide) mode
    have test := layout.execute w
    rw [if_pos run]
    split
    · rename_i bad
      have status := layout.status w
      rw [if_pos bad] at test status
      exact (next.then_tail image (by decide) test).then_tail image (by decide) status
    · rename_i good
      rw [if_neg good] at test
      exact pad (next.then_tail image (by decide) test) 1
  · have mode := layout.mode w
    rw [scan, if_pos run] at mode
    have next := hit.then_tail image (by decide) mode
    have test := layout.status w
    rw [if_neg run]
    split
    · rename_i bad
      rw [if_pos bad] at test
      exact pad (next.then_tail image (by decide) test) 1
    · rename_i good
      rw [if_neg good] at test
      exact pad (next.then_tail image (by decide) test) 1

def LiteralResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site)
    (v : Registers) (index ptr pc d p len fuel n : Nat) (m : RAM) (bs : Bytes) : Prop :=
  if n ≤ 520 ∧ n ≤ bs.length then
    let a := subspan v p len n bs m
    Operands domain v d p len a (bs.drop n) ∧
    readLE a 8 (base v+48) = RVReader.borrowed p (len-bs.length) ∧
    readLE a 8 (base v+56) = n ∧
    ∃ u, Active domain v pc d u a ∧ u 22 = index ∧ u 26 = ptr ∧
      Link.AtPC text domain s (fuel+30) (if v 13 = 0 then l.start+79 else l.start+39) u a
  else
    ∃ t, Preserved v t ∧ t 10 = 0 ∧ Link.AtPC text domain s (fuel+47) pc t m

theorem Literal.run (layout : Literal (loadLinked text 0) l take)
    (leaf : Link.Leaf text take rsTakeBytes)
    (ids : Layout (loadLinked text 0) l) (pop : Pop (loadLinked text 0) l)
    (hit : Link.AtPC text domain s fuel (l.start+52) w m) (state : Active domain v pc d w m)
    (stack : Mapped domain 176 (base v)) (input : Operands domain v d p len m bs)
    (source : readLE m 4 (base v+68) = 0) (length : readLE m 4 (base v+64) = n) :
    LiteralResult text domain s l v (w 22) (w 26) pc d p len fuel n m bs := by
  obtain ⟨ctx, branch⟩ := layout.choose leaf.toImage hit state stack source
  rw [if_pos rfl] at branch
  obtain ⟨ready, size, next⟩ := layout.limit leaf.toImage branch ctx stack length
  unfold LiteralResult
  by_cases small : n ≤ 520
  · rw [if_pos small] at next
    obtain ⟨u, live, index, ptr, status, done⟩ :=
      layout.borrow leaf next ready input (size small)
    have result := layout.route leaf.toImage done live.scan
    by_cases ok : n ≤ bs.length
    · rw [if_pos ⟨small, ok⟩]
      rw [if_pos ok] at status
      rw [if_neg (by omega : u 10 ≠ 0)] at result
      have top := state.frame.top
      rw [state.sp] at top
      obtain ⟨reader, data, count⟩ := input.span top ok
      exact ⟨reader, data, count, u, live, index, ptr, result⟩
    · rw [if_neg (fun h => ok h.2)]
      rw [if_neg ok] at status
      rw [if_pos status] at result
      rw [subspan, Take.after, if_neg ok] at result live
      exact live.reject leaf.toImage ids pop result
  · rw [if_neg (fun h => small h.1)]
    rw [if_neg small] at next
    exact ready.reject leaf.toImage ids pop (pad next 25)

/-- Source zero in the release parser is exactly the borrowed span
path. In particular a rejected length consumes no payload bytes. -/
theorem PairResult.literal {a : RAM} {index ptr : Nat} {tail rest : Bytes}
    (pair : PairResult text domain s l v index ptr pc d p len fuel a bs)
    (layout : Literal (loadLinked text 0) l take) (leaf : Link.Leaf text take rsTakeBytes)
    (ids : Layout (loadLinked text 0) l) (pop : Pop (loadLinked text 0) l)
    (stack : Mapped domain 176 (base v))
    (first : u32 bs = some (0,tail)) (second : u32 tail = some (n,rest)) :
    (∀ cursors, readArg cursors bs = if n ≤ 520 ∧ n ≤ rest.length then
      some (.literal (rest.take n), rest.drop n) else none) ∧
    LiteralResult text domain s l v index ptr pc d p len (fuel+118) n a rest := by
  rw [PairResult, first] at pair
  obtain ⟨source, pair⟩ := pair
  rw [second] at pair
  obtain ⟨length, input, u, state, idx, desc, hit⟩ := pair
  refine ⟨?_, ?_⟩
  · intro cursors
    by_cases small : n ≤ 520
    · simp [readArg, first, second, guard, small]
      change ((if n ≤ rest.length then some (rest.take n, rest.drop n) else none).bind
        fun t => some (Arg.literal t.1, t.2)) = _
      split <;> rfl
    · simp [readArg, first, second, guard, small, failure]
  · rw [← idx, ← desc]
    exact layout.run leaf ids pop hit state stack input source length

theorem PairResult.bank {a : RAM} {index ptr source : Nat} {tail rest : Bytes}
    (pair : PairResult text domain s l v index ptr pc d p len fuel a bs)
    (layout : Literal (loadLinked text 0) l take) (image : Link.Image text)
    (stack : Mapped domain 176 (base v))
    (first : u32 bs = some (source,tail)) (bank : source ≠ 0)
    (second : u32 tail = some (n,rest)) :
    (∀ cursors, readArg cursors bs = if source ≤ 2*cursors then
      some (.fromBank source n, rest) else none) ∧
    Operands domain v d p len a rest ∧ readLE a 4 (base v+64) = n ∧
    ∃ u, Active domain v pc d u a ∧ u 22 = index ∧ u 26 = ptr ∧
      u 11 = rv.signed 32 source ∧ Link.AtPC text domain s (fuel+120) (l.start+54) u a := by
  rw [PairResult, first] at pair
  obtain ⟨stored, pair⟩ := pair
  rw [second] at pair
  obtain ⟨length, input, u, state, idx, desc, hit⟩ := pair
  obtain ⟨live, next⟩ := layout.choose image hit state stack stored
  rw [if_neg bank] at next
  refine ⟨?_, input, length, _, live, idx, desc, rfl, next⟩
  intro cursors
  by_cases valid : source ≤ 2*cursors <;>
    simp [readArg, first, second, bank, guard, valid, failure]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
