import RegScript.CSource.Physical.Effects

namespace RegScript.CSource.Physical
open VM ResidentRegisters

private theorem named_source (m : Machine ctx) (r : Register) (ord : Option Nat) :
    ReleaseMachine.source ord r.val.toUInt8 (view m) = some (m.cells.view r,view m) := by
  have i := r.isLt
  have width := UInt8.toNat_ofNat_of_lt' (show r.val < 2^8 from by omega)
  simp [ReleaseMachine.source,width,i]
  rfl

private def borrowed (m : Machine ctx) (r : Register) : ValueInput :=
  (m.cells.input r).get (by simp [File.input_eq])

private theorem borrowed_names (m : Machine ctx) (r : Register) :
    (borrowed m r).names m.cells ctx.backing m.table (m.cells.view r) := by
  simp only [borrowed,File.input_eq,Option.get_some]
  exact Or.inl ⟨r,rfl,rfl,rfl⟩

/-- Read the register pointer once. Charge its captured length before
writing the bank. Paying the debit leaves the input memory unchanged. -/
private def fromRegister (r : Register) (ord : Option Nat) (unit : Nat)
    (op : Bytes → ReleaseMachine.Op Unit)
    (store : (m : Machine ctx) → (x : ValueInput) → {v : Bytes} → x.names m.cells ctx.backing m.table v →
      Option (Unit × Machine ctx))
    (correct : ∀ (m : Machine ctx) (x : ValueInput) {v : Bytes} (names : x.names m.cells ctx.backing m.table v),
      (store m x names).map (fun (u,z) => (u,view z)) = op v (view m)) :
    Action ctx (do
      let v ← ReleaseMachine.source ord r.val.toUInt8
      ReleaseMachine.debit (RestrictedC.unitsProgram.eval v.length unit)
      op v) where
  run m := do
    let x := borrowed m r
    let paid ← m.balance.pay (RestrictedC.unitsProgram.eval x.length unit)
    store {m with balance := paid} x (v := m.cells.view r) (borrowed_names m r)
  correct := by
    intro m
    let cost := RestrictedC.unitsProgram.eval (m.cells.view r).length unit
    have charge := (debit (ctx := ctx) cost).correct m
    simp only [debit] at charge
    simp only [StateT.bind,bind,named_source,Option.bind_some,ValueInput.names_length (borrowed_names m r)]
    rw [← charge]
    cases m.balance.pay cost with
    | none => rfl
    | some paid => exact correct {m with balance := paid} _ (borrowed_names m r)

def pushFrontRegister (ord : Option Nat) (r : Register) (unit id : Nat) :
    Action ctx (do
      let v ← ReleaseMachine.source ord r.val.toUInt8
      ReleaseMachine.debit (RestrictedC.unitsProgram.eval v.length unit)
      ReleaseMachine.pushFront id v) :=
  fromRegister r ord unit (ReleaseMachine.pushFront id)
    (fun m => m.pushFrontInput id) (fun m => m.pushFrontInput_eq id)

def pushRegister (ord : Option Nat) (r : Register) (unit id : Nat) (ow : Bool) :
    Action ctx (do
      let v ← ReleaseMachine.source ord r.val.toUInt8
      ReleaseMachine.debit (RestrictedC.unitsProgram.eval v.length unit)
      ReleaseMachine.push id ow v) :=
  fromRegister r ord unit (ReleaseMachine.push id ow)
    (fun m => m.pushInput id ow) (fun m => m.pushInput_eq id ow)

def replaceRegister (ord : Option Nat) (r : Register) (unit id age : Nat) :
    Action ctx (do
      let v ← ReleaseMachine.source ord r.val.toUInt8
      ReleaseMachine.debit (RestrictedC.unitsProgram.eval v.length unit)
      ReleaseMachine.replace id age v) :=
  fromRegister r ord unit (ReleaseMachine.replace id age)
    (fun m => m.replaceInput id age) (fun m => m.replaceInput_eq id age)

end RegScript.CSource.Physical
