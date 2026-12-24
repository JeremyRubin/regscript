import BatchWord

/-! Execute the two ULEB32 calls and their status branches. An
invalid word returns through the caller's saved frame. On success
both output slots must agree with the release parser. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId ReleaseBatch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def malformed (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc fuel pos : Nat) (a : RAM) (bs : Bytes) : Prop :=
  (∀ cursors, readArg cursors bs = none) ∧
  readLE a 8 (v 11+16) = pos ∧
  ∃ t, Preserved v t ∧ t 10 = 0 ∧ Link.AtPC text domain s fuel pc t a

def PairResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site)
    (v : Registers) (index ptr pc d p len fuel : Nat) (a : RAM) (bs : Bytes) : Prop :=
  match u32 bs with
  | none => malformed text domain s v pc (fuel+76)
      (len-bs.length + consumedDigits (bs.map UInt8.toFin)) a bs
  | some (source, tail) =>
    readLE a 4 (base v+68) = source ∧
    match u32 tail with
    | none => malformed text domain s v pc (fuel+135)
        (len-tail.length + consumedDigits (tail.map UInt8.toFin)) a bs
    | some (n, rest) =>
      readLE a 4 (base v+64) = n ∧ Operands domain v d p len a rest ∧
      ∃ u, Active domain v pc d u a ∧ u 22 = index ∧ u 26 = ptr ∧
        Link.AtPC text domain s (fuel+118) (l.start+52) u a

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v w : Registers} {pc d p len fuel reader : Nat} {m : RAM} {bs : Bytes}

theorem Words.run (layout : Words (loadLinked text 0) l reader)
    (leaf : Link.Leaf text reader ulebBytes)
    (ids : Layout (loadLinked text 0) l) (pop : Pop (loadLinked text 0) l)
    (hit : Link.AtPC text domain s fuel (l.start+42) w m)
    (state : Active domain v pc d w m) (input : Operands domain v d p len m bs) :
    ∃ a, PairResult text domain s l v (w 22) (w 26) pc d p len fuel a bs ∧
      ∀ i, (i < v 11+16 ∨ v 11+24 ≤ i) → (i < base v+64 ∨ base v+72 ≤ i) → a i = m i := by
  obtain ⟨u, a, live, index, desc, next, pos, same, valid⟩ :=
    layout.selector.read leaf hit state input (by decide)
  cases first : u32 bs with
  | none =>
    rw [first] at next
    refine ⟨a, ?_, fun i outside _ => same i outside (.inl first)⟩
    rw [PairResult, first]
    exact ⟨fun _ => by simp [readArg, first], pos, live.reject leaf.toImage ids pop next⟩
  | some pair =>
    obtain ⟨source, tail⟩ := pair
    rw [first] at next
    obtain ⟨suffix, written⟩ := valid source tail first
    obtain ⟨z, b, ctx, idx, ptr, done, cursor, keep, parsed⟩ :=
      layout.argument.read leaf next live suffix (by decide)
    have top := state.frame.top
    rw [state.sp] at top
    have := input.sep.reader
    have saved : readLE b 4 (base v+68) = source := by
      refine (read_same _ _ ?_).trans written
      exact fun i lo hi => keep i (by omega) (.inr (by omega))
    refine ⟨b, ?_, ?_⟩
    · rw [PairResult, first]
      refine ⟨saved, ?_⟩
      cases second : u32 tail with
      | none =>
        rw [second] at done
        exact ⟨fun _ => by simp [readArg, first, second], cursor,
          ctx.reject leaf.toImage ids pop done⟩
      | some pair =>
        obtain ⟨n, rest⟩ := pair
        rw [second] at done
        obtain ⟨remaining, arg⟩ := parsed n rest second
        exact ⟨arg, remaining, z, ctx, idx.trans index, ptr.trans desc, done⟩
    · intro i outside away
      exact (keep i outside (.inr (by omega))).trans (same i outside (.inr (by omega)))

/-- A positive arity starts the pair at argument zero. The same
two reader calls are reused on later trips around the loop. -/
theorem Arguments.first {ptr : Nat} {n : UInt8}
    (args : Arguments text domain s l v pc d fuel m ptr n)
    (positive : n.toNat ≠ 0) (input : Operands domain v d p len m bs)
    (words : Words (loadLinked text 0) l reader) (leaf : Link.Leaf text reader ulebBytes)
    (ids : Layout (loadLinked text 0) l) (pop : Pop (loadLinked text 0) l) :
    ∃ a, PairResult text domain s l v 0 ptr pc d p len (fuel+4) a bs ∧
      ∀ i, (i < v 11+16 ∨ v 11+24 ≤ i) → (i < base v+64 ∨ base v+72 ≤ i) → a i = m i := by
  obtain ⟨w, state, whereAt, _, enter⟩ := args
  rw [if_neg positive] at enter
  have pair := words.run leaf ids pop enter.2 state input
  rw [enter.1, whereAt] at pair
  exact pair

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
