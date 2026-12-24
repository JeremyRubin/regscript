import RegScript.CSource.Batch.Borrow
import RegScript.CSource.Batch.Replay
import RegScript.CSource.Physical.Transfer

namespace RegScript.CSource.BatchCursor
open Physical (Invocation Machine)
open ReleaseBatch (Effects)
open BankMemmove (Memory)
open VM ResidentRegisters

variable {ctx : Invocation}

structure CellServices (move : Nat → Nat → Machine ctx → Option (Nat × Machine ctx))
    (peek : Nat → Nat → Machine ctx → Option Bytes)
    (debit : Nat → Machine ctx → Option (Machine ctx))
    (write : Nat → Bytes → Machine ctx → Option (Machine ctx)) : Prop where
  advance : ∀ i n s, move i n s = (Physical.moveCursor i n).run s
  read : ∀ id age s, peek id age s = s.table.peek id age
  pay : ∀ n s, debit n s = (s.balance.pay n).map fun balance => {s with balance}
  store : ∀ (r : Register) (v : Bytes) (size : v.length ≤ 520) (s : Machine ctx),
    write r.val v s =
      some {s with cells := s.cells.computed ctx.backing ctx.bankBytes s.table.arena r v size}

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

private theorem deliver_eq (e : Effects (Machine ctx)) (ops : CellServices e.move e.peek e.debit e.write)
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

/-- A cursor argument moves the program-wide age before the read.
The bank pointer is stable across that update and the register copy. -/
def transfer (e : Effects (Machine ctx)) (banks : Bytes) : Loader (Machine ctx) :=
  fun dest s a => do
    match a with
    | .literal v =>
      let paid ← e.debit (1+(v.length+7)/8) s
      e.write dest v paid
    | .fromBank selector n =>
      let id ← banks[(selector-1)/2]?
      let (age,t) ← (Physical.moveCursor selector n).run s
      let span ← s.borrow s.cursorMemory id.toNat age
      deliver t t.cursorMemory dest span

theorem transfer_eq (e : Effects (Machine ctx)) (ops : CellServices e.move e.peek e.debit e.write)
    (banks : Bytes) (dest : Nat) (named : dest < 15) :
    transfer e banks dest = ReleaseBatch.load e banks dest := by
  funext s a
  cases a with
  | literal v => rfl
  | fromBank selector n =>
    simp only [transfer,ReleaseBatch.load,ops.advance,ops.read,bind]
    cases banks[(selector-1)/2]? with
    | none => rfl
    | some id =>
      simp only [Option.bind_some]
      cases moved : (Physical.moveCursor selector n).run s with
      | none => rfl
      | some pair =>
        obtain ⟨age,t⟩ := pair
        simp only [Option.bind_some]
        cases hit : s.borrow s.cursorMemory id.toNat age with
        | none =>
          obtain ⟨_,_,_,rfl⟩ := Physical.moveCursor_step moved
          change none = (s.table.peek id.toNat age).bind _
          rw [s.borrow_miss _ hit]
          rfl
        | some span =>
          obtain ⟨ok,short,length,value⟩ := s.borrow_saved moved hit
          rw [Option.bind_some,deliver_eq e ops t _ dest named span ok short length,value]
          simp only [pure,Option.bind_some,length]

end RegScript.CSource.BatchCursor
