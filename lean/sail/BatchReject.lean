import BatchRecord

/-! A failed readArg or readArgs returns INVALID through the original
caller. Partial progress can affect only scratch and the cursor. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId ReleaseBatch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Outside (v : Registers) (a m : RAM) :=
  ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i

def ReturnedTo (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v : Registers) (pc status : Nat) (m : RAM) : Prop :=
  ∃ fuel u a, Preserved v u ∧ u 10 = status ∧ Link.AtPC text domain s fuel pc u a ∧ Outside v a m

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v w : Registers} {pc d p len ptr index fuel count take reader cursors status : Nat}
  {n : UInt8} {m a : RAM} {bs : Bytes}

theorem Outside.trans {b : RAM} (h : Outside v b a) (earlier : Outside v a m) : Outside v b m :=
  fun i sp rd => (h i sp rd).trans (earlier i sp rd)

theorem ReturnedTo.before (back : ReturnedTo text domain s v pc status a)
    (same : Outside v a m) : ReturnedTo text domain s v pc status m := by
  obtain ⟨cost, u, z, abi, result, hit, kept⟩ := back
  exact ⟨cost, u, z, abi, result, hit, kept.trans same⟩

theorem PairResult.reject (pair : PairResult text domain s l v index ptr pc d p len fuel a bs)
    (code : ArgumentCode text l reader take)
    (stack : Mapped domain 176 (base v)) (scan : v 13 = 1)
    (bindings : Bindings domain v d cursors a) (invalid : readArg cursors bs = none) :
    ReturnedTo text domain s v pc 0 a := by
  have finish {k : Nat} (ret : ∃ t, Preserved v t ∧ t 10 = 0 ∧ Link.AtPC text domain s k pc t a) :
      ReturnedTo text domain s v pc 0 a := by
    obtain ⟨t, abi, status, hit⟩ := ret
    exact ⟨k, t, a, abi, status, hit, fun _ _ _ => rfl⟩
  cases first : u32 bs with
  | none =>
    rw [PairResult, first] at pair
    exact finish pair.2.2
  | some firstPair =>
    obtain ⟨source, tail⟩ := firstPair
    cases second : u32 tail with
    | none =>
      rw [PairResult, first] at pair
      obtain ⟨_, step⟩ := pair
      rw [second] at step
      exact finish step.2.2
    | some secondPair =>
      obtain ⟨size, suffix⟩ := secondPair
      by_cases zero : source = 0
      · subst source
        obtain ⟨eq, result⟩ :=
          pair.literal code.literal code.span code.ids code.pop stack first second
        rw [eq] at invalid
        unfold LiteralResult at result
        split at invalid
        · contradiction
        · rename_i bad
          rw [if_neg bad] at result
          exact finish result
      · obtain ⟨eq, _, length, u, live, _, _, sel, hit⟩ :=
          pair.bank code.literal code.uleb.toImage stack first zero second
        rw [eq] at invalid
        obtain ⟨c, cursor⟩ := code.cursor
        have result := cursor.run code.uleb.toImage code.ids code.pop hit live stack
          bindings scan sel zero length
        split at invalid
        · contradiction
        · rename_i bad
          rw [if_neg bad] at result
          exact finish result

theorem Iteration.reject (atArg : Iteration text domain s l v pc d ptr fuel count n w m)
    (code : ArgumentCode text l reader take) (input : Operands domain v d p len m bs)
    (stack : Mapped domain 176 (base v)) (scan : v 13 = 1)
    (bindings : Bindings domain v d cursors m) (field : Field domain v 1 (ptr+26))
    (invalid : readArgs cursors count bs = none) : ReturnedTo text domain s v pc 0 m := by
  induction count generalizing fuel w m bs with
  | zero => contradiction
  | succ count ih =>
    rw [readArgs] at invalid
    cases first : readArg cursors bs with
    | none =>
      have hit := atArg.hit
      rw [if_neg (by omega : count+1 ≠ 0)] at hit
      obtain ⟨a, pair, words⟩ := code.words.run code.uleb code.ids code.pop hit atArg.live input
      have top := atArg.live.frame.top
      rw [atArg.live.sp] at top
      have same : Outside v a m := fun i sp rd => words i rd (by omega)
      exact (pair.reject code stack scan (bindings.keep same) first).before same
    | some pair =>
      obtain ⟨arg, tail⟩ := pair
      obtain ⟨u, b, next, data, same⟩ := atArg.argument code input stack scan bindings field first
      have bad : readArgs cursors count tail = none := by
        cases rest : readArgs cursors count tail with
        | none => rfl
        | some other => simp [first, rest] at invalid
      exact (ih next data (bindings.keep same) bad).before same

theorem Arguments.reject (start : Arguments text domain s l v pc d fuel m ptr n)
    (code : ArgumentCode text l reader take) (input : Operands domain v d p len m bs)
    (stack : Mapped domain 176 (base v)) (scan : v 13 = 1)
    (bindings : Bindings domain v d cursors m) (field : Field domain v 1 (ptr+26))
    (arity : readLE m 1 (ptr+26) = n.toNat)
    (invalid : readArgs cursors n.toNat bs = none) : ReturnedTo text domain s v pc 0 m := by
  obtain ⟨t, state, location, _, hit⟩ := start
  by_cases zero : n.toNat = 0
  · rw [zero, readArgs] at invalid
    contradiction
  rw [if_neg zero] at hit
  have iter : Iteration text domain s l v pc d ptr (fuel+4) n.toNat n t m :=
    ⟨state, location, by rw [hit.1, Nat.zero_add], arity, by rw [if_neg zero]; exact hit.2⟩
  exact iter.reject code input stack scan bindings field invalid

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
