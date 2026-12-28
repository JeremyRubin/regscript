import RegScript.CSource.Physical.StoreDefined
import RegScript.CSource.Physical.ToBank

namespace RegScript.CSource.Physical
open VM DeclaredBanks ResidentRegisters

variable {ctx : Invocation}

/-- The table invariant is part of the machine. A checked store may
install a table only on the successful branch of the inner option. -/
private def Machine.updated (m : Machine ctx) (out : Option (α × Table))
    (good : ∀ u t, out = some (u,t) → t.valid ∧ t.fits ctx.bankBytes) :
    Option (α × Machine ctx) :=
  match out with
  | some (u,t) => some (u,{m with table := t,valid := (good u t rfl).1,fits := (good u t rfl).2})
  | none => none

private def Machine.checkedUpdate (m : Machine ctx) (out : Option (Option (Unit × Table)))
    (good : ∀ u t, out = some (some (u,t)) → t.valid ∧ t.fits ctx.bankBytes) :
    Option (Option (Unit × Machine ctx)) :=
  match out with
  | none => none
  | some result => some (m.updated result fun u t ok => good u t (congrArg some ok))

private theorem Machine.checkedUpdate_eq (m : Machine ctx) {out : Option (Option (Unit × Table))}
    {result : Option (Unit × Table)} (same : out = some result)
    (good : ∀ u t, out = some (some (u,t)) → t.valid ∧ t.fits ctx.bankBytes) :
    m.checkedUpdate out good =
      some (m.updated result fun u t h => good u t (same.trans (congrArg some h))) := by
  subst out
  rfl

def Machine.checkedPushInput (m : Machine ctx) (id : Nat) (ow : Bool) (x : ValueInput)
    {v : Bytes} (names : x.names m.cells ctx.backing m.table v) :=
  m.checkedUpdate (m.cells.checkedPush ctx.backing ctx.bankBytes m.table id ow x) fun _ _ h => by
    rw [m.cells.push_defined ctx.backing m.valid m.fits m.bound id ow names,
      m.cells.push_eq ctx.backing m.valid m.fits m.bound id ow names] at h
    have done := Option.some.inj h
    exact ⟨table_push_valid _ _ _ _ m.valid done,update_fits m.fits done⟩

theorem Machine.pushInput_defined (m : Machine ctx) (id : Nat) (ow : Bool) (x : ValueInput)
    {v : Bytes} (names : x.names m.cells ctx.backing m.table v) :
    m.checkedPushInput id ow x names = some (m.pushInput id ow x names) := by
  rw [Machine.checkedPushInput,m.checkedUpdate_eq
    (m.cells.push_defined ctx.backing m.valid m.fits m.bound id ow names)]
  rfl

def Machine.checkedReplaceInput (m : Machine ctx) (id age : Nat) (x : ValueInput)
    {v : Bytes} (names : x.names m.cells ctx.backing m.table v) :=
  m.checkedUpdate (m.cells.checkedReplace ctx.backing ctx.bankBytes m.table id age x) fun _ _ h => by
    rw [m.cells.replace_defined ctx.backing m.valid m.fits m.bound id age names,
      m.cells.replace_eq ctx.backing m.valid m.fits m.bound id age names] at h
    have done := Option.some.inj h
    exact ⟨table_replace_valid _ _ _ _ m.valid done,update_fits m.fits done⟩

theorem Machine.replaceInput_defined (m : Machine ctx) (id age : Nat) (x : ValueInput)
    {v : Bytes} (names : x.names m.cells ctx.backing m.table v) :
    m.checkedReplaceInput id age x names = some (m.replaceInput id age x names) := by
  rw [Machine.checkedReplaceInput,m.checkedUpdate_eq
    (m.cells.replace_defined ctx.backing m.valid m.fits m.bound id age names)]
  rfl

theorem push_defined (m : Machine ctx) (id : Nat) (ow : Bool) (v : Bytes) :
    m.checkedPushInput id ow (.buffer v) (v := v) rfl = some ((push id ow v).run m) :=
  m.pushInput_defined id ow (.buffer v) (v := v) rfl

private def Machine.registerInput (m : Machine ctx) (r : Register) :=
  (m.cells.input r).get (by simp [File.input_eq])

private theorem Machine.register_names (m : Machine ctx) (r : Register) :
    (m.registerInput r).names m.cells ctx.backing m.table (m.cells.view r) := by
  simp only [Machine.registerInput,File.input_eq,Option.get_some]
  exact Or.inl ⟨r,rfl,rfl,rfl⟩

/-- A failed debit rejects before copying the register. On success
the same captured register pointer supplies the bank payload. -/
def Machine.checkedPushRegister (m : Machine ctx) (r : Register) (unit id : Nat) (ow : Bool) :=
  let x := m.registerInput r
  match m.balance.pay (RestrictedC.unitsProgram.eval x.length unit) with
  | none => some none
  | some paid => Machine.checkedPushInput {m with balance := paid} id ow x (m.register_names r)

theorem pushRegister_defined (m : Machine ctx) (ord : Option Nat) (r : Register)
    (unit id : Nat) (ow : Bool) :
    m.checkedPushRegister r unit id ow = some ((pushRegister ord r unit id ow).run m) := by
  let x := m.registerInput r
  change _ = some ((m.balance.pay (RestrictedC.unitsProgram.eval x.length unit)).bind fun paid =>
    Machine.pushInput {m with balance := paid} id ow x (m.register_names r))
  rw [Machine.checkedPushRegister]
  cases m.balance.pay (RestrictedC.unitsProgram.eval x.length unit) with
  | none => rfl
  | some p => exact Machine.pushInput_defined {m with balance := p} id ow x (m.register_names r)

def Machine.checkedReplaceRegister (m : Machine ctx) (r : Register) (unit id age : Nat) :=
  let x := m.registerInput r
  match m.balance.pay (RestrictedC.unitsProgram.eval x.length unit) with
  | none => some none
  | some paid => Machine.checkedReplaceInput {m with balance := paid} id age x (m.register_names r)

theorem replaceRegister_defined (m : Machine ctx) (ord : Option Nat) (r : Register)
    (unit id age : Nat) :
    m.checkedReplaceRegister r unit id age = some ((replaceRegister ord r unit id age).run m) := by
  let x := m.registerInput r
  change _ = some ((m.balance.pay (RestrictedC.unitsProgram.eval x.length unit)).bind fun paid =>
    Machine.replaceInput {m with balance := paid} id age x (m.register_names r))
  rw [Machine.checkedReplaceRegister]
  cases m.balance.pay (RestrictedC.unitsProgram.eval x.length unit) with
  | none => rfl
  | some p => exact Machine.replaceInput_defined {m with balance := p} id age x (m.register_names r)

end RegScript.CSource.Physical
