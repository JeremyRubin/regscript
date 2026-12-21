import RegScript.CSource.Physical.Effects
import RegScript.CSource.Physical.Transfer
import RegScript.CSource.Physical.Value

namespace RegScript.CSource.Physical
open VM ReleaseWords ResidentRegisters

variable {ctx : Invocation}

def Machine.value (m : Machine ctx) (x : ValueInput) : Bytes :=
  x.bytes (m.cells.shared ctx.backing ctx.bankBytes m.table.arena)

def Machine.live (m : Machine ctx) (x : ValueInput) : Prop :=
  x.names m.cells ctx.backing m.table (m.value x)

private def Machine.assign (m : Machine ctx) (r : Register) (x : ValueInput)
    (live : m.live x) (size : x.length ≤ 520) : File :=
  match x with
  | .buffer v => m.cells.computed ctx.backing ctx.bankBytes m.table.arena r v size
  | .digest c i => m.cells.receiveDigest ctx.backing ctx.bankBytes m.table.arena r c i
  | .pointer src n =>
    have ok := (ValueInput.pointer_valid m.fits m.bound live).1
    let input := m.cells.withBanks ctx.backing ctx.bankBytes m.table.arena
    input.receive providers r ⟨some src,n⟩ ok size

/-- Use the destination and both flags recovered from rs_write_value
and push. Only the named branch can construct a register and pass
its length bound to the imported cell writer. -/
def Machine.forward (m : Machine ctx) (dst : Nat) (x : ValueInput) (live : m.live x) :
    Option (Unit × Machine ctx) :=
  MemoryServices.destination dst x.length (fun id ow => m.pushInput id ow x (v := m.value x) live)
    (fun named size => some ((),{m with cells := m.assign ⟨dst,named⟩ x live size}))

theorem Machine.write_named (m : Machine ctx) (r : Register) (v : Bytes) (size : v.length ≤ 520) :
    m.forward r.val (.buffer v) rfl =
      some ((),{m with cells := m.cells.computed ctx.backing ctx.bankBytes m.table.arena r v size}) := by
  have named := r.isLt
  simp [Machine.forward,MemoryServices.destination,RestrictedC.WriteProgram.eval,
    ValueInput.length,Nat.ne_of_lt named,Nat.not_le_of_lt named,Nat.not_lt_of_ge size,Machine.assign]

def write (dst : Nat) (v : Bytes) : Action ctx (ReleaseMachine.write dst v) where
  run m := m.forward dst (.buffer v) rfl
  correct m := by
    by_cases stack : dst = 15
    · subst dst
      simp only [Machine.forward,MemoryServices.destination,MemoryServices.write_code,
        RestrictedC.writeProgram,RestrictedC.WriteProgram.eval]
      exact (push 0 false v).correct m
    by_cases sizes : dst < 15 ∧ v.length ≤ 520
    · dsimp only
      rw [m.write_named ⟨dst,sizes.1⟩ v sizes.2]
      exact (m.cells.computed_view ctx.backing ctx.bankBytes m.table.arena
        ⟨dst,sizes.1⟩ v sizes.2 (view m) rfl).symm
    · have bad : 15 ≤ dst ∨ 520 < v.length := by omega
      simp [Machine.forward,MemoryServices.destination,RestrictedC.WriteProgram.eval,
        ValueInput.length,bad,ReleaseMachine.write,stack,sizes,guard,failure,StateT.bind,bind]
      rfl

/-- Even self-assignment and a source in bank zero agree on the
entire successor machine, including bytes outside the new value. -/
theorem Machine.forward_eq (m : Machine ctx) (dst : Nat) (x : ValueInput) (live : m.live x) :
    m.forward dst x live = (write dst (m.value x)).run m := by
  have len : (m.value x).length = x.length := ValueInput.bytes_length _ _
  simp only [write,Machine.forward,MemoryServices.destination,RestrictedC.WriteProgram.eval,
    show (ValueInput.buffer (m.value x)).length = x.length from len]
  split
  · split
    · rfl
    let id := MemoryServices.writeCode.bank
    let ow := MemoryServices.writeCode.overwrite
    have hit := m.cells.push_eq ctx.backing m.valid m.fits m.bound id ow (x := x) (v := m.value x) live
    have same := hit.trans (m.cells.push_eq ctx.backing m.valid m.fits m.bound id ow
      (x := .buffer (m.value x)) (v := m.value x) rfl).symm
    unfold Machine.pushInput
    congr 1
  split
  · rfl
  · rename_i last bad
    cases x with
    | buffer v => rfl
    | digest c i =>
      have result := m.cells.receive_digest (bankBytes := ctx.bankBytes) (a := m.table.arena)
        ctx.backing ⟨dst,by omega⟩ c i (by rw [(c.slots i).property]; decide)
      exact congrArg (fun cells => some ((),{m with cells})) result
    | pointer src n =>
      have ok := (ValueInput.pointer_valid m.fits m.bound live).1
      have short : n ≤ 520 := Nat.le_of_not_gt (not_or.mp bad).2
      have size : (m.value (.pointer src n)).length ≤ 520 := len.symm ▸ short
      have result := m.cells.receive_computed (bankBytes := ctx.bankBytes) (a := m.table.arena)
        ctx.backing ⟨dst,by omega⟩ ⟨some src,n⟩ ok short size
      exact congrArg (fun cells => some ((),{m with cells})) result

end RegScript.CSource.Physical
