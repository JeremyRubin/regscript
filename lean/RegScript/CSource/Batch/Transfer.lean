import RegScript.CSource.Batch.Borrow
import RegScript.CSource.Batch.Replay

namespace RegScript.CSource.BatchCursor
open Physical (Invocation Machine)
open ReleaseBatch (Arg Effects)
open BankMemmove (Memory)

variable {ctx : Invocation}

def ReadsTable (peek : Nat → Nat → Machine ctx → Option Bytes) : Prop :=
  ∀ id age s, peek id age s = s.table.peek id age

theorem ReadsTable.bounded {e : Effects (Machine ctx)} (reads : ReadsTable e.peek) : Bounded e := by
  intro id age s v hit
  rw [reads] at hit
  exact peek_bound s.table s.valid _ _ _ hit

/-- Charge the captured length. The bank input stays a pointer until
after the native cursor store and a successful debit. -/
def transfer (e : Effects (Machine ctx)) (o : Order) (banks : Bytes) : Loader (Machine ctx) :=
  fun dest m s a => do
    match a with
    | .literal v =>
      let paid ← e.debit (1+(v.length+7)/8) s
      return (m,← e.write dest v paid)
    | .fromBank i n =>
      let id ← banks[i]?
      let age ← BatchAge.distance (get o (s.memory m).byte ctx.backing.origin i) n.toUInt32
      let span ← s.borrow m id.toNat age
      let next := put o m ctx.backing.origin i age.toUInt32
      let paid ← e.debit (1+(span.len+7)/8) s
      let written ← e.write dest (span.bytes (s.memory next)) paid
      return (next,written)

theorem transfer_eq (e : Effects (Machine ctx)) (reads : ReadsTable e.peek)
    (o : Order) (banks : Bytes) (fits : banks.length ≤ ctx.backing.slots) :
    transfer e o banks = load e o ctx.backing.origin banks := by
  funext dest m s a
  cases a with
  | literal v => rfl
  | fromBank i n =>
    cases selected : banks[i]? with
    | none => simp [transfer,load,selected]
    | some id =>
      have live := Nat.lt_of_lt_of_le (List.getElem_of_getElem? selected).1 fits
      simp only [transfer,load,selected,s.get o m live,bind,Option.bind_some]
      cases BatchAge.distance (get o m ctx.backing.origin i) n.toUInt32 with
      | none => rfl
      | some age =>
        simp only [Option.bind_some,reads id.toNat age s]
        cases hit : s.borrow m id.toNat age with
        | none => rw [s.borrow_miss m hit]; rfl
        | some span =>
          obtain ⟨_,_,length,value⟩ := s.borrow_saved o m live hit
          have saved : s.saveAge o m i age.toUInt32 = s.memory (put o m ctx.backing.origin i age.toUInt32) := by
            unfold Physical.Machine.saveAge
            rw [s.put o m live]
            rfl
          rw [saved] at length value
          simp only [value,pure,Option.bind_some,length]

end RegScript.CSource.BatchCursor
