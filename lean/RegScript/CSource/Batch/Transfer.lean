import RegScript.CSource.Batch.Borrow
import RegScript.CSource.Batch.Replay
import RegScript.CSource.Physical.Transfer

namespace RegScript.CSource.BatchCursor
open Physical (Invocation Machine)
open ReleaseBatch (Effects)
open BankMemmove (Memory)
open VM ResidentRegisters

variable {ctx : Invocation}

structure CellServices (peek : Nat → Nat → Machine ctx → Option Bytes)
    (debit : Nat → Machine ctx → Option (Machine ctx))
    (write : Nat → Bytes → Machine ctx → Option (Machine ctx)) : Prop where
  read : ∀ id age s, peek id age s = s.table.peek id age
  pay : ∀ n s, debit n s = (s.balance.pay n).map fun balance => {s with balance}
  store : ∀ (r : Register) (v : Bytes) (size : v.length ≤ 520) (s : Machine ctx),
    write r.val v s =
      some {s with cells := s.cells.computed ctx.backing ctx.bankBytes s.table.arena r v size}

theorem CellServices.bounded {e : Effects (Machine ctx)}
    (ops : CellServices e.peek e.debit e.write) : Bounded e := by
  intro id age s v hit
  rw [ops.read] at hit
  exact peek_bound s.table s.valid _ _ _ hit

/-- Use the saved pointer in the live allocation. Between arguments
the cursor image travels separately from the register file. -/
private def deliver (s : Machine ctx) (next : Memory) (dest : Nat) (span : CellWrite.Span) :
    Option (Machine ctx) := do
  let balance ← s.balance.pay (1+(span.len+7)/8)
  let _ : Decidable (span.valid (s.memory next)) := by
    cases p : span.data <;> simp only [CellWrite.Span.valid,p] <;> infer_instance
  if h : dest < 15 ∧ span.valid (s.memory next) ∧ span.len ≤ 520 then
    let input := s.cells.withBanks {ctx.backing with mem := next} ctx.bankBytes s.table.arena
    let written := input.receive providers ⟨dest,h.1⟩ span h.2.1 h.2.2
    return {s with balance,cells := written.withBanks ctx.backing ctx.bankBytes s.table.arena}
  else none

private theorem deliver_eq (e : Effects (Machine ctx)) (ops : CellServices e.peek e.debit e.write)
    (s : Machine ctx) (next : Memory) (dest : Nat) (named : dest < 15) (span : CellWrite.Span)
    (ok : span.valid (s.memory next)) (short : span.len ≤ 520)
    (length : (span.bytes (s.memory next)).length = span.len) :
    deliver s next dest span =
      (e.debit (1+(span.len+7)/8) s).bind (e.write dest (span.bytes (s.memory next))) := by
  let r : Register := ⟨dest,named⟩
  let b := {ctx.backing with mem := next}
  let value := span.bytes (s.memory next)
  have size : value.length ≤ 520 := length.symm ▸ short
  have result := s.cells.receive_computed (bankBytes := ctx.bankBytes) (a := s.table.arena)
    b r span ok short size
  have full := congrArg (fun f : File => f.withBanks ctx.backing ctx.bankBytes s.table.arena) result
  have written := full.trans (s.cells.computed_rebase (bankBytes := ctx.bankBytes)
    (a := s.table.arena) b ctx.backing.mem r value size)
  rw [ops.pay]
  unfold deliver
  cases s.balance.pay (1+(span.len+7)/8) with
  | none => rfl
  | some balance =>
    simp only [bind,Option.bind_some,Option.map_some,dif_pos (And.intro named (And.intro ok short)),pure]
    exact (congrArg (fun cells => some {s with balance,cells}) written).trans
      (ops.store r value size {s with balance}).symm

/-- Literal inputs use the value service. Bank inputs keep the original
pointer through the native cursor store, debit and register write. -/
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
      return (next,← deliver s next dest span)

theorem transfer_eq (e : Effects (Machine ctx)) (ops : CellServices e.peek e.debit e.write)
    (o : Order) (banks : Bytes) (fits : banks.length ≤ ctx.backing.slots)
    (dest : Nat) (named : dest < 15) :
    transfer e o banks dest = load e o ctx.backing.origin banks dest := by
  funext m s a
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
        simp only [Option.bind_some,ops.read]
        cases hit : s.borrow m id.toNat age with
        | none => rw [s.borrow_miss m hit]; rfl
        | some span =>
          obtain ⟨ok,short,length,value⟩ := s.borrow_saved o m live hit
          have saved : s.saveAge o m i age.toUInt32 = s.memory (put o m ctx.backing.origin i age.toUInt32) := by
            unfold Physical.Machine.saveAge
            rw [s.put o m live]
            rfl
          rw [saved] at ok length value
          rw [Option.bind_some,deliver_eq e ops s _ dest named span ok short length]
          simp only [value,pure,Option.bind_some,length,Option.bind_assoc]

end RegScript.CSource.BatchCursor
