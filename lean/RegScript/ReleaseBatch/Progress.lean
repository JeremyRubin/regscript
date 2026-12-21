import RegScript.ReleaseBatch

namespace RegScript.ReleaseBatch

theorem arg_suffix (count : Nat) (bs t : Bytes) (a : Arg) (h : readArg count bs=some (a,t)) :
    t <:+ bs := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    unfold readArg at h
    by_cases src : b.toNat≤count
    · simp only [src,guard,if_true,pure,bind,Option.bind_some] at h
      cases hs : u32 bs with
      | none => simp [hs] at h
      | some pair =>
        obtain ⟨v,r⟩ := pair
        have suff := (u32_suffix hs).trans (List.suffix_cons b bs)
        by_cases z : b=0
        · simp only [hs,Option.bind_some,z,if_true] at h
          change ((if v≤520 then some () else none).bind fun _ =>
            (if v≤r.length then some (r.take v,r.drop v) else none).bind
              fun p => some (Arg.literal p.1,p.2)) = some (a,t) at h
          split at h <;> simp_all only [Option.bind_none,Option.bind_some,reduceCtorEq]
          split at h <;> simp_all only [Option.bind_none,Option.bind_some,reduceCtorEq,Option.some.injEq,Prod.mk.injEq]
          obtain ⟨_,rfl⟩ := h
          exact (List.drop_suffix _ _).trans suff
        · simp [hs,z] at h; obtain ⟨_,rfl⟩ := h; exact suff
    · simp [src,guard,failure] at h

/-- Even a call with no arguments must consume its routine ID. -/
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

theorem args_suffix (count k : Nat) (bs t : Bytes) (as : List Arg) (ok : readArgs count k bs=some (as,t)) :
    t <:+ bs := by
  induction k generalizing bs t as with
  | zero => cases ok; simp
  | succ k ih =>
    simp only [readArgs,bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨a,r,one,xs,rest,more,_,rfl⟩ := ok
    exact (ih r _ xs more).trans (arg_suffix count bs r a one)

theorem record_short (as : Bytes) (c : Nat) (bs t : Bytes) (x : Call) (h : record as c bs=some (x,t)) :
    t.length<bs.length := by
  simp only [record,bind,Option.bind_eq_some_iff,Prod.exists] at h
  obtain ⟨id,r,hs,b,_,xs,r',doneArgs,_,rfl⟩ := h
  have hi := u32_short hs
  have lo := (args_suffix _ _ _ _ _ doneArgs).length_le
  omega

theorem records_fuel (as : Bytes) (count : Nat) (bs : Bytes) (k j : Nat) (hk : bs.length≤k) (hj : bs.length≤j) :
    records as count k bs = records as count j bs := by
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
        cases h : record as count (b::bs) with
        | none => rfl
        | some p =>
          obtain ⟨x,t⟩ := p
          have ht := record_short _ _ _ _ _ h
          simp only [List.length_cons] at *
          simp only [bind,Option.bind_some,ih t j (by omega) (by omega)]

private theorem wireArgs_suffix (e : Effects σ) (banks : Bytes) (n dest : Nat)
    (wire : Bytes) (ages : List Nat) (s : σ) {next : Bytes} {cursors : List Nat} {t : σ}
    (ok : wireArgs e banks n dest wire ages s = some (next,cursors,t)) :
    next <:+ wire := by
  induction n generalizing dest wire ages s with
  | zero => cases ok; simp
  | succ n ih =>
    simp only [wireArgs,bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨arg,rest,read,cs,u,_,tail⟩ := ok
    exact (ih _ _ cs u tail).trans (arg_suffix banks.length wire rest arg read)

/-- The same bound works during effectful replay. A failed charge, write
or call stops the loop before the next ID is read. -/
theorem wireVisit_fuel (e : Effects σ) (arities banks : Bytes) (ordinal : Nat) (wire : Bytes)
    (ages : List Nat) (s : σ) (k j : Nat) (hk : wire.length ≤ k) (hj : wire.length ≤ j) :
    wireVisit e arities banks ordinal k wire ages s =
      wireVisit e arities banks ordinal j wire ages s := by
  induction k generalizing j wire ages s with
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
        cases read : u32 (b::bs) with
        | none => rfl
        | some pair =>
          obtain ⟨id,rest⟩ := pair
          simp only [Option.bind_some]
          congr 1
          funext arity
          congr 1
          funext paid
          cases args : wireArgs e banks arity.toNat 0 rest ages (e.dispatch paid) with
          | none => rfl
          | some result =>
            obtain ⟨next,cs,t⟩ := result
            have less := Nat.lt_of_le_of_lt (wireArgs_suffix e banks _ _ _ _ _ args).length_le (u32_short read)
            simp only [Option.bind_some]
            congr 1
            funext u
            exact ih next cs u j (by omega) (by omega)

end RegScript.ReleaseBatch
