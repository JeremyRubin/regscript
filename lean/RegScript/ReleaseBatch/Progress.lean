import RegScript.ReleaseBatch

namespace RegScript.ReleaseBatch

/-- Each decoded integer consumes at least one byte. -/
theorem u32_short {wire rest : Bytes} {n : Nat} (ok : u32 wire = some (n,rest)) :
    rest.length < wire.length := by
  have parsed := (Option.filter_eq_some_iff.mp ok).1
  cases wire with
  | nil => contradiction
  | cons b bs =>
    rw [readDigits] at parsed
    split at parsed
    · cases parsed; simp
    · simp only [bind,Option.bind_eq_some_iff,Prod.exists,pure,Option.some.injEq,Prod.mk.injEq] at parsed
      obtain ⟨_,_,digits,_,_,_,rfl⟩ := parsed
      exact Nat.lt_succ_of_le (digits_suffix digits).length_le

/-- Even a call with no arguments must consume its one-byte routine ID. -/
theorem record_short (as : Bytes) (c : Nat) (bs t : Bytes) (x : Call) (h : record as c bs=some (x,t)) :
    t.length<bs.length := by
  cases bs with
  | nil => contradiction
  | cons id bs =>
    simp only [record,bind,Option.bind_eq_some_iff,Prod.exists] at h
    obtain ⟨_,_,_,_,doneArgs,_,rfl⟩ := h
    exact Nat.lt_succ_of_le (args_suffix _ _ _ _ _ doneArgs).length_le

theorem records_fuel (marker : Nat → Bool) (as : Bytes) (count : Nat) (bs : Bytes) (k j : Nat) (hk : bs.length≤k) (hj : bs.length≤j) :
    records as count marker k bs = records as count marker j bs := by
  induction k generalizing bs j with
  | zero => have e := List.eq_nil_of_length_eq_zero (by omega : bs.length=0); subst bs; cases j <;> rfl
  | succ k ih =>
    cases bs with
    | nil => cases j <;> rfl
    | cons b bs =>
      cases j with
      | zero => simp at hj
      | succ j =>
        simp only [records]
        split
        · rfl
        cases h : record as count (b::bs) with
        | none => rfl
        | some p =>
          obtain ⟨x,t⟩ := p
          have ht := record_short _ _ _ _ _ h
          simp only [List.length_cons] at *
          simp only [bind,Option.bind_some,ih t j (by omega) (by omega)]

private theorem wireArgs_suffix (e : Effects σ) (banks : Bytes) (n dest : Nat)
    (wire : Bytes) (s : σ) {next : Bytes} {t : σ}
    (ok : wireArgs e banks n dest wire s = some (next,t)) :
    next <:+ wire := by
  induction n generalizing dest wire s with
  | zero => cases ok; simp
  | succ n ih =>
    simp only [wireArgs,bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨arg,rest,read,u,_,tail⟩ := ok
    exact (ih _ _ u tail).trans (arg_suffix banks.length wire rest arg read)

/-- The same bound works during effectful replay. A failed charge, write
or call stops the loop before the next ID is read. -/
theorem wireVisit_fuel (e : Effects σ) (arities banks : Bytes) (wire : Bytes)
    (s : σ) (k j : Nat) (hk : wire.length ≤ k) (hj : wire.length ≤ j) :
    wireVisit e arities banks k wire s =
      wireVisit e arities banks j wire s := by
  induction k generalizing j wire s with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
    cases j <;> rfl
  | succ k ih =>
    cases wire with
    | nil => cases j <;> rfl
    | cons b bs =>
      cases j with
      | zero => simp at hj
      | succ j =>
        simp only [wireVisit,bind]
        split
        · rfl
        congr 1
        funext arity
        congr 1
        funext paid
        cases args : wireArgs e banks arity.toNat 0 bs (e.dispatch paid) with
        | none => rfl
        | some result =>
          obtain ⟨next,t⟩ := result
          have less := (wireArgs_suffix e banks _ _ _ _ args).length_le
          simp only [List.length_cons] at hk hj
          simp only [Option.bind_some]
          congr 1
          funext u
          exact ih next u j (by omega) (by omega)

/-- A later malformed field cannot rescue a marker. Conversely, every
record in a completed batch has passed the marker test. -/
theorem records_clear {as : Bytes} {count : Nat} {marker : Nat → Bool}
    {fuel : Nat} {wire rest : Bytes} {calls : List Call}
    (done_ : records as count marker fuel wire = some (.parsed calls rest)) :
    ∀ c ∈ calls, marker c.id = false := by
  induction fuel generalizing wire calls with
  | zero => cases wire <;> contradiction
  | succ fuel ih =>
    cases wire with
    | nil => contradiction
    | cons id bs =>
      rw [records] at done_
      split at done_
      · cases done_; simp
      simp only [bind,Option.bind_eq_some_iff,Prod.exists] at done_
      obtain ⟨call,next,_,tail⟩ := done_
      split at tail
      · cases tail
      rename_i clear
      obtain ⟨result,ok,hit⟩ := Option.bind_eq_some_iff.mp tail
      cases result with
      | marker => cases hit
      | parsed cs suffix =>
        cases hit
        intro c mem
        rcases List.mem_cons.mp mem with rfl | member
        · exact Bool.eq_false_iff.mpr clear
        · exact ih ok _ member

end RegScript.ReleaseBatch
