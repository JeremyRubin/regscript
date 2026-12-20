import RegScript.CSource.Batch.Replay

namespace RegScript.CSource.BatchCursor
open ReleaseBatch CellWrite BankMemmove

private def suffix (m : Memory) (p : Pointer) (n : Nat) := BankMemmove.arena m (p.add (4*n))

private theorem loaded_bank (e : Effects σ) (o : Order) (p : Pointer) (banks : Bytes) (slots : Nat)
    (fits : banks.length ≤ slots) (dest : Nat) (m : Memory) (s : σ) (a : Arg) (n : Memory) (u : σ)
    (ok : load e o p banks dest m s a = some (n,u)) : suffix n p slots = suffix m p slots := by
  cases a with
  | literal v =>
    simp only [load,bind,Option.bind_some,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,eq⟩ := ok; cases eq; rfl
  | fromBank slot v =>
    simp only [load,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨id,found,_,_,v',_,⟨_,next⟩,made,_,_,_,_,eq⟩ := ok
    cases made
    cases eq
    exact put_bank o m p slots slot _ (Nat.lt_of_lt_of_le (List.getElem_of_getElem? found).1 fits)

private theorem args_bank (e : Effects σ) (o : Order) (p : Pointer) (banks : Bytes) (slots : Nat)
    (fits : banks.length ≤ slots) (count dest : Nat) (wire : Bytes) (r : Reader) (m : Memory) (s : σ)
    (tail : Reader) (next : Memory) (u : σ)
    (ok : arguments e o p banks wire count dest r m s = some (tail,next,u)) :
    suffix next p slots = suffix m p slots := by
  induction count generalizing dest r m s with
  | zero => cases ok; rfl
  | succ count ih =>
    simp only [arguments,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨a,rest⟩,_,⟨changed,st⟩,load,go⟩ := ok
    exact (ih _ _ _ _ go).trans (loaded_bank e o p banks slots fits dest m s a changed st load)

private theorem visit_bank (e : Effects σ) (o : Order) (p : Pointer) (arities banks : Bytes) (slots : Nat)
    (fits : banks.length ≤ slots) (ordinal fuel : Nat) (wire : Bytes) (r : Reader)
    (m : Memory) (s : σ) (next : Memory) (u : σ)
    (ok : visit e o p arities banks wire ordinal fuel r m s = some (next,u)) :
    suffix next p slots = suffix m p slots := by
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
      exact (ih tail changed callee go).trans (args_bank e o p banks slots fits arity.toNat 0 wire body m
        (e.dispatch paid) tail changed t args)

/-- All successful intermediate cursor mutations respect the allocation
boundary, including when this BATCH uses fewer slots than another BATCH. -/
theorem replay_bank (e : Effects σ) (o : Order) (p : Pointer) (arities banks wire : Bytes)
    (slots visits : Nat) (fits : banks.length ≤ slots) (m next : Memory) (s u : σ)
    (ok : replay e o p arities banks wire visits m s = some (next,u)) :
    BankMemmove.arena next (p.add (4*slots)) = BankMemmove.arena m (p.add (4*slots)) := by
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
    exact (ih n t more).trans ((visit_bank e o p arities banks slots fits ord wire.length wire
      (Reader.start wire) (reset m p banks.length) deb n t iter).trans (reset_bank m p slots banks.length fits))

end RegScript.CSource.BatchCursor
