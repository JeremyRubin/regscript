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

def write (dst : Nat) (v : Bytes) : Action ctx (ReleaseMachine.write dst v) := by
  by_cases stack : dst = 15
  · subst dst; exact push 0 false v
  · by_cases sizes : dst < 15 ∧ v.length ≤ 520
    · let r : Register := ⟨dst,sizes.1⟩
      exact ⟨fun m =>
          let cells := m.cells.computed ctx.backing ctx.bankBytes m.table.arena r v sizes.2
          some ((),{m with cells}),
        fun m => (m.cells.computed_view ctx.backing ctx.bankBytes m.table.arena
          r v sizes.2 (view m) rfl).symm⟩
    · refine ⟨failure,?_⟩
      intro m
      simp [ReleaseMachine.write,stack,sizes,guard,failure,StateT.bind,bind]
      rfl

/-- rs_write_value keeps the original source pointer when forwarding
to either write_cell or a non-overwriting push into bank zero. -/
def Machine.forward (m : Machine ctx) (dst : Nat) (x : ValueInput) (live : m.live x) :
    Option (Unit × Machine ctx) :=
  if dst = 15 then m.pushInput 0 false x (v := m.value x) live
  else match x with
  | .buffer v => (write dst v).run m
  | .pointer src n =>
    if h : dst < 15 then
      have ready := ValueInput.pointer_valid m.valid m.fits m.bound live
      let input := m.cells.withBanks ctx.backing ctx.bankBytes m.table.arena
      let cells := input.receive providers ⟨dst,h⟩ ⟨some src,n⟩ ready.1 ready.2
      some ((),{m with cells})
    else none

/-- Even self-assignment and a source in bank zero agree on the
entire successor machine, including bytes outside the new value. -/
theorem Machine.forward_eq (m : Machine ctx) (dst : Nat) (x : ValueInput) (live : m.live x) :
    m.forward dst x live = (write dst (m.value x)).run m := by
  by_cases last : dst = 15
  · subst dst
    change m.pushInput 0 false x live = m.pushInput 0 false (.buffer (m.value x)) (v := m.value x) rfl
    have hit := m.cells.push_eq ctx.backing m.valid m.fits m.bound 0 false (x := x) (v := m.value x) live
    have same := hit.trans (m.cells.push_eq ctx.backing m.valid m.fits m.bound 0 false
      (x := .buffer (m.value x)) (v := m.value x) rfl).symm
    unfold Machine.pushInput
    congr 1
  cases x with
  | buffer v => rw [Machine.forward,if_neg last]; rfl
  | pointer src n =>
    obtain ⟨ok,short⟩ := ValueInput.pointer_valid m.valid m.fits m.bound live
    have size : (m.value (.pointer src n)).length ≤ 520 := by
      rw [Machine.value,ValueInput.bytes_length]
      exact short
    by_cases named : dst < 15
    · have eq := m.cells.receive_computed (bankBytes := ctx.bankBytes) (a := m.table.arena)
        ctx.backing ⟨dst,named⟩ ⟨some src,n⟩ ok short size
      simp only [Machine.forward,last,if_false,named,dif_pos,write,size,true_and]
      exact congrArg (fun cells => some ((),{m with cells})) eq
    · simp [Machine.forward,last,named,write,failure]
      rfl

end RegScript.CSource.Physical
