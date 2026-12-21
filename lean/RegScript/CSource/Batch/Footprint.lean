import RegScript.CSource.Batch.Replay

namespace RegScript.CSource.BatchCursor
open ReleaseBatch CellWrite BankMemmove

/-- The table lookup precedes the cursor read. Even when a later
debit or peek fails, the load cannot observe any other memory. -/
theorem load_inside (e : Effects σ) (o : Order) (p : Pointer) (banks : Bytes) {slots : Nat}
    (fits : banks.length ≤ slots) (dest : Nat) (m n : Memory) (s : σ) (a : Arg)
    (same : ∀ q, inCursors p slots q → m q = n q) :
    (load e o p banks dest m s a).map Prod.snd =
    (load e o p banks dest n s a).map Prod.snd := by
  cases a with
  | literal v => simp [load,pure,Function.comp_def]
  | fromBank slot v =>
    cases sel : banks[slot]? with
    | none => simp [load,sel]
    | some id =>
      have live := Nat.lt_of_lt_of_le (List.getElem_of_getElem? sel).1 fits
      simp [load,sel,get_inside o p live same,pure,Function.comp_def]

private theorem loaded_outside (e : Effects σ) (o : Order) (p : Pointer) (banks : Bytes) (slots : Nat)
    (fits : banks.length ≤ slots) (q : Pointer) (outside : ¬ inCursors p slots q)
    (dest : Nat) (m : Memory) (s : σ) (a : Arg) (n : Memory) (u : σ)
    (ok : load e o p banks dest m s a = some (n,u)) : n q = m q := by
  cases a with
  | literal v =>
    simp only [load,bind,Option.bind_some,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,eq⟩ := ok; cases eq; rfl
  | fromBank slot v =>
    simp only [load,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨id,found,_,_,v',_,⟨_,next⟩,made,_,_,_,_,eq⟩ := ok
    cases made
    cases eq
    exact put_outside o m p slots slot _ (Nat.lt_of_lt_of_le (List.getElem_of_getElem? found).1 fits) q outside

private theorem args_outside (e : Effects σ) (o : Order) (p : Pointer) (banks : Bytes) (slots : Nat)
    (fits : banks.length ≤ slots) (q : Pointer) (outside : ¬ inCursors p slots q)
    (count dest : Nat) (wire : Bytes) (r : Reader) (m : Memory) (s : σ)
    (tail : Reader) (next : Memory) (u : σ)
    (ok : arguments (load e o p banks) banks.length wire count dest r m s = some (tail,next,u)) :
    next q = m q := by
  induction count generalizing dest r m s with
  | zero => cases ok; rfl
  | succ count ih =>
    simp only [arguments,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨a,rest⟩,_,⟨changed,st⟩,load,go⟩ := ok
    exact (ih _ _ _ _ go).trans (loaded_outside e o p banks slots fits q outside dest m s a changed st load)

private theorem visit_outside (e : Effects σ) (o : Order) (p : Pointer) (arities banks : Bytes) (slots : Nat)
    (fits : banks.length ≤ slots) (q : Pointer) (outside : ¬ inCursors p slots q)
    (ordinal fuel : Nat) (wire : Bytes) (r : Reader)
    (m : Memory) (s : σ) (next : Memory) (u : σ)
    (ok : visit e (load e o p banks) arities banks.length wire ordinal fuel r m s = some (next,u)) :
    next q = m q := by
  induction fuel generalizing r m s with
  | zero =>
    by_cases done : r.pos ≥ r.len <;> simp [visit,done] at ok
    exact ok.1 ▸ rfl
  | succ fuel ih =>
    rw [visit] at ok
    split at ok
    · cases ok; rfl
    · simp only [bind,Option.bind_eq_some_iff] at ok
      obtain ⟨⟨id,body⟩,_,arity,_,paid,_,⟨tail,changed,t⟩,args,callee,_,go⟩ := ok
      exact (ih tail changed callee go).trans (args_outside e o p banks slots fits q outside arity.toNat 0 wire body m
        (e.dispatch paid) tail changed t args)

/-- Every successful visit preserves bytes before and after the cursor
prefix and every byte in other blocks. The bound may be the length
of this batch's table or the peak across all batches. -/
theorem replay_outside (e : Effects σ) (o : Order) (p : Pointer) (arities banks wire : Bytes)
    (slots visits : Nat) (fits : banks.length ≤ slots) (q : Pointer) (outside : ¬ inCursors p slots q)
    (m next : Memory) (s u : σ)
    (ok : replay e (load e o p banks) p arities banks.length wire visits m s = some (next,u)) :
    next q = m q := by
  unfold replay at ok
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨paid,first,run⟩ := ok
  clear first
  generalize List.range visits = ords at run
  induction ords generalizing m paid with
  | nil => cases run; rfl
  | cons ord ords ih =>
    simp only [List.foldlM_cons,bind,Option.bind_eq_some_iff] at run
    obtain ⟨⟨n,t⟩,one,more⟩ := run
    obtain ⟨deb,_,iter⟩ := one
    exact (ih n t more).trans ((visit_outside e o p arities banks slots fits q outside ord wire.length wire
      (Reader.start wire) (reset m p banks.length) deb n t iter).trans (reset_outside m p slots banks.length fits q outside))

theorem replay_bank (e : Effects σ) (o : Order) (p : Pointer) (arities banks wire : Bytes)
    (slots visits : Nat) (fits : banks.length ≤ slots) (m next : Memory) (s u : σ)
    (ok : replay e (load e o p banks) p arities banks.length wire visits m s = some (next,u)) :
    BankMemmove.arena next (p.add (4*slots)) = BankMemmove.arena m (p.add (4*slots)) := by
  funext i
  unfold BankMemmove.arena
  apply replay_outside e o p arities banks wire slots visits fits _ _ m next s u ok
  simp only [inCursors, Pointer.add]
  omega

end RegScript.CSource.BatchCursor
