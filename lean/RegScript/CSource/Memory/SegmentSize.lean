import RegScript.CSource.Memory.OperandSize
import RegScript.CSource.Memory.Bounds
import RegScript.CSource.Hash.Chain
import RegScript.CSource.Physical.Segments

namespace RegScript.CSource.Physical
open VM ReleaseMachine

variable {ctx : Invocation}

/-- A successful physical step leaves another machine with the register
and live bank invariants needed to bound the next read. -/
private theorem next {op : Op α} (action : Action ctx op)
    {m : Machine ctx} {k : α → Op β} {out : β} {t : State}
    (ok : (op >>= k) (view m) = some (out,t)) :
    ∃ a u, op (view m) = some (a,view (ctx := ctx) u) ∧ k a (view u) = some (out,t) := by
  change ((op (view m)).bind fun p => k p.1 p.2) = _ at ok
  rw [← action.correct m] at ok ⊢
  cases got : action.run m with
  | none => rw [got] at ok; cases ok
  | some pair =>
    rw [got] at ok
    obtain ⟨a,u⟩ := pair
    exact ⟨a,u,rfl,ok⟩

private theorem append_size (m : Machine ctx) {ord : Option Nat} {sel : UInt8}
    {parts out : List Bytes} {t : State} (short : ∀ v ∈ parts, v.length ≤ 520)
    (ok : appendSegment ord parts sel (view m) = some (out,t)) :
    ∀ v ∈ out, v.length ≤ 520 := by
  unfold appendSegment at ok
  dsimp only at ok
  split at ok
  · unfold ReleaseMachine.bank at ok
    simp only [bind,StateT.bind] at ok
    cases slot : (view m).banks[0]? with
    | none => rw [slot] at ok; cases ok
    | some b =>
      rw [slot] at ok
      simp only [Option.bind_some,pure,StateT.pure] at ok
      unfold guard at ok
      split at ok
      · cases ok
        intro v mem
        rcases List.mem_append.mp mem with old | fresh
        · exact short v old
        · exact bank_size m (List.mem_of_getElem? slot) (List.mem_of_mem_drop fresh)
      · cases ok
  · unfold guard at ok
    split at ok
    · change ((ReleaseMachine.source ord sel (view m)).bind
        fun p => some (parts ++ [p.1],p.2)) = _ at ok
      obtain ⟨⟨v,u⟩,read,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      intro x mem
      rcases List.mem_append.mp mem with old | fresh
      · exact short x old
      · rw [List.mem_singleton.mp fresh]
        exact source_value_size m read
    · cases ok

private theorem collect_size (m : Machine ctx) {ord : Option Nat} {steps : List Nat}
    {parts out : List Bytes} {t : State} (short : ∀ v ∈ parts, v.length ≤ 520)
    (ok : MemoryServices.collect ord steps parts (view m) = some (out,t)) :
    ∀ v ∈ out, v.length ≤ 520 := by
  induction steps generalizing m parts with
  | nil => cases ok; exact short
  | cons i is ih =>
    rw [MemoryServices.collect,List.foldlM_cons] at ok
    have step := bindAction (codeByte (ctx := ctx)) fun sel => (append ord parts sel).val
    have same : (do MemoryServices.append ord parts (← ReleaseReaders.codeByte)) =
        (do appendSegment ord parts (← ReleaseMachine.codeByte)) := by
      simp only [MemoryServices.append_eq,ReleaseReaders.codeByte_eq]
    rw [same] at ok
    obtain ⟨more,u,read,rest⟩ := next step ok
    obtain ⟨sel,w,_,added⟩ := next codeByte read
    exact ih u (append_size w short added) rest

theorem segmentList_sizes {ord : Option Nat} {n : Nat} {m u : Machine ctx} {parts : List Bytes}
    (ok : (segmentList ord n).run m = some (parts,u)) :
    parts.length ≤ 64 ∧ ∀ v ∈ parts, v.length ≤ 520 := by
  have read := (segmentList ord n).correct m
  rw [ok,Option.map_some,← MemoryServices.segmentList_eq] at read
  have h : MemoryServices.segmentList ord n (view m) = some (parts,view u) := read.symm
  refine ⟨MemoryServices.segmentList_bound h,?_⟩
  rw [MemoryServices.segmentList_loop] at h
  obtain ⟨_,_,_,pay⟩ := next (guardAction _) h
  obtain ⟨_,state,_,loop⟩ := next (debit _) pay
  simp only [bind,StateT.bind] at loop
  obtain ⟨⟨_,_⟩,found,last⟩ := Option.bind_eq_some_iff.mp loop
  obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp last
  cases eq
  exact collect_size state (by simp) found

theorem segment_sizes {ord : Option Nat} {m u : Machine ctx} {parts : List Bytes}
    (ok : (segments ord).run m = some (parts,u)) :
    parts.length ≤ 64 ∧ ∀ v ∈ parts, v.length ≤ 520 := by
  simp only [segments,bindAction,bind,StateT.bind] at ok
  obtain ⟨⟨_,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp ok
  exact segmentList_sizes hit

/-- Bound every partial sum, including the full length before a size
guard. Even adding both CHAIN fields cannot wrap a 32-bit size_t. -/
theorem segment_total {ord : Option Nat} {m u : Machine ctx} {parts : List Bytes}
    (ok : (segments ord).run m = some (parts,u)) (packed : UInt8) :
    (∀ left right, parts = left ++ right → HashVector.totalLength left ≤ 64 * 520) ∧
    HashVector.totalLength parts + HashChain.counterWidth packed.toNat +
      HashChain.nodeSize packed.toNat < 2^32 := by
  obtain ⟨count,short⟩ := segment_sizes ok
  have sum (left right : List Bytes) (eq : parts = left ++ right) :
      HashVector.totalLength left ≤ 64 * 520 := by
    rw [HashVector.totalLength,HashVector.initial]
    subst parts
    exact ValueOperand.sum_safe _ _ count short
  refine ⟨sum,?_⟩
  have := sum parts [] (by simp)
  have small := packed.toNat_lt
  rw [HashChain.counter_eq,HashChain.size_eq]
  omega

end RegScript.CSource.Physical
