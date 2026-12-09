import RegScript.CSourceBaseValue
import RegScript.CValueSegments

namespace RegScript.CSource.Segments
open VM MixedExec

private theorem collect_bounds (vm : Machine) (it : Option UInt8) (sels : Bytes) (stack parts : List Bytes)
    (named : ∀ r, (vm.registers r).length ≤ 520) (stored : ∀ v ∈ stack, v.length ≤ 520)
    (bounded : ∀ v ∈ parts, v.length ≤ 520) (capacity : parts.length ≤ 64)
    {bs rest : List Bytes} (got : collectSegments vm (it.map UInt8.toNat) sels stack parts = some (bs,rest)) :
    bs.length ≤ 64 ∧ ∀ v ∈ bs, v.length ≤ 520 := by
  induction sels generalizing stack parts with
  | nil => cases got; exact ⟨capacity,bounded⟩
  | cons sel tail ih =>
    simp only [collectSegments] at got
    split at got
    · simp only [bind, Option.bind_eq_some_iff] at got
      obtain ⟨_, check, recur⟩ := got
      have room : sel.toNat-128+1 ≤ stack.length ∧ parts.length+(sel.toNat-128+1) ≤ 64 := by
        simp only [guard, Bool.and_eq_true, decide_eq_true_eq] at check
        split at check <;> simp_all [failure]
      apply ih _ _ (fun v mem => stored v (List.mem_of_mem_drop mem)) _ _ recur
      · intro v mem
        obtain h | h := List.mem_append.mp mem
        · exact bounded v h
        · exact stored v (List.mem_of_mem_take (List.mem_reverse.mp h))
      · simp only [List.length_append, List.length_reverse, List.length_take, Nat.min_eq_left room.1]
        exact room.2
    · simp only [bind, Option.bind_eq_some_iff] at got
      obtain ⟨_, check, v, src, recur⟩ := got
      have room : parts.length < 64 := by
        by_cases h : parts.length < 64 <;> simp_all [guard, failure]
      have sourceSize : v.length ≤ 520 := by
        simp only [Machine.source] at src
        split at src
        · cases src; apply named
        split at src
        · cases src; simp
        split at src
        · cases src; simp; omega
        split at src
        · cases it <;> cases src; simp
        · contradiction
      apply ih _ _ stored _ _ recur
      · intro b mem
        obtain h | h := List.mem_append.mp mem
        · exact bounded b h
        · have eq : b = v := by simpa using h
          exact eq ▸ sourceSize
      · simp; omega

theorem bounds (e : Env σ) (s : State σ) (ord : Option UInt8) (count : UInt8) (sels : Bytes)
    {sizeMax budget : Nat} (good : Valid e s sizeMax budget) {parts : List Bytes} {vm : Machine}
    (run : VM.segments (view e s) (ord.map UInt8.toNat) count sels = some (parts,vm)) :
    parts.length ≤ 64 ∧ ∀ v ∈ parts, v.length ≤ 520 := by
  rw [segments_forward] at run
  simp only [bind, Option.bind_eq_some_iff, Prod.exists] at run
  obtain ⟨_, _, paid, first, bs, stack, collect, done, _, eq⟩ := run
  cases eq
  unfold Machine.debit at first
  split at first
  · cases first
    obtain ⟨_, _, ⟨free, owns⟩, _⟩ := good
    apply collect_bounds _ ord sels _ [] owns.named _ (by simp) (by decide) collect
    intro v mem
    change v ∈ (Dest.observe e.d e.layout s.cells).mainIds.map _ at mem
    obtain ⟨i, live, rfl⟩ := List.mem_map.mp mem
    exact (owns.live i (List.mem_append_left _ live)).2
  · contradiction

end RegScript.CSource.Segments
