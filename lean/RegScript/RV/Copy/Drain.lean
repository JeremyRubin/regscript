import RegScript.RV.Copy.Calls

namespace RegScript.RVCopyLiterals
open RV64 Zstd Zstd.LiteralSource

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- For every partition of the remaining literal count, repeated
invocations on one contiguous destination accept exactly when the
reference drain succeeds. Only the first call receives initialized
cursors as a hypothesis. Every subsequent call uses the returned RAM. -/
theorem drive_drain {r : Registers} {m : RAM} {tree : Huffman} {ls : List Lane}
    {sp f work lit dst stream avail segment left kind : Nat} (old : ByteArray) (ns : List Nat)
    (stack : Stack r sp) (layout : Layout sp lit f work dst left)
    (table : TableMemory m tree f work)
    (cursors : Cursors m sp lit dst left segment stream left avail ls)
    (partition : ns.sum = left) (total : left < 2^31) (width : segment < 2^31)
    (mode : readLE m 4 (lit+8) = kind) (compressed : kind = 2 ∨ kind = 3)
    (streamAt : readLE m 4 (lit+80) = stream) (leftAt : readLE m 4 (lit+12) = left)
    (segmentAt : readLE m 4 (lit+84) = segment) (availAt : readLE m 4 (lit+88) = avail) :
    let spec := drain old (ls.map (Lane.literal tree))
    ∃ after, calls r f lit dst m ns = some (spec.isSome, after) ∧
      (∀ p, Readable sp lit dst left p → after p = m p) ∧
      ∀ output, spec = some output → readLE after 4 (lit+12) = 0 ∧
        Appended old output after dst left := by
  dsimp only
  induction ns generalizing m dst ls stream left avail old with
  | nil =>
    have empty : left = 0 := partition.symm
    subst empty
    rw [cursors.exhausted]
    refine ⟨m, rfl, fun _ _ => rfl, ?_⟩
    intro output ok
    change some old = some output at ok
    rw [← Option.some.inj ok]
    exact ⟨leftAt, ⟨rfl, by simp, by simp⟩⟩
  | cons n ns ih =>
    rw [List.sum_cons] at partition
    have fits : n ≤ left := by omega
    have room := layout.room
    let args := invoke r f lit dst n
    have entry : Stack args sp := stack.invoke (by have := layout.header; omega)
      (by have := layout.record; omega) (by omega) (by omega)
    have step := drive_coded old entry (f := f) rfl (lit := lit) rfl (dst := dst) rfl
      (n := n) rfl layout fits table cursors fits total width mode compressed
      streamAt leftAt segmentAt availAt
    dsimp only at step
    rw [calls, ← copy_drain old n _ (by rw [cursors.remaining]; exact fits)]
    dsimp only
    generalize executed : (linked copyLiteralsBytes (codedFuel n) args).drive m = run at step ⊢
    obtain ⟨preserved, loaded, tag, result⟩ := step
    have first (p : Nat) (hp : Readable sp lit dst left p) : run.2 p = m p :=
      preserved p ⟨hp.1, hp.2.1, by have := hp.2.2; omega⟩
    cases decoded : copy old n (ls.map (Lane.literal tree)) with
    | none =>
      rw [decoded] at result
      have failed := answer_of_returned (flag := false) result
      rw [failed]
      exact ⟨run.2, rfl, first, fun _ h => by contradiction⟩
    | some pair =>
      obtain ⟨mid, rest⟩ := pair
      rw [decoded] at result
      obtain ⟨done, count, appended, next⟩ := result
      obtain ⟨lanes, i, a, source, fresh, idx, seg, available⟩ := next
      have ok := answer_of_returned (flag := true) done
      rw [ok]
      simp only [bind, Option.bind_some, if_true]
      rw [source]
      obtain ⟨after, ran, same, final⟩ :=
        ih mid (layout.rest n fits) loaded fresh (by omega) (by omega) tag idx count seg available
      refine ⟨after, ran, ?_, ?_⟩
      · intro p hp
        refine (same p ⟨hp.1, hp.2.1, ?_⟩).trans (first p hp)
        have := hp.2.2
        omega
      · intro output good
        obtain ⟨drained, bytes⟩ := final output good
        have out := layout.output
        have sep := layout.separate
        have all := appended.join bytes fun j hj => same _ (by unfold Readable; omega)
        rw [Nat.add_sub_of_le fits] at all
        exact ⟨drained, all⟩

end RegScript.RVCopyLiterals
