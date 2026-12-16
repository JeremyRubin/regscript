import RegScript.BankTable
import RegScript.BankBorrows
import RegScript.ReleaseBankOps

namespace RegScript.CSource.DeclaredBanks
open BankStorage VM

/-- The persistent part of physical bank execution is one arena, its
descriptor table and the remaining meter. All other fields of the VM
can be supplied by the surrounding instruction. -/
structure Storage where
  table : Table
  remaining : Nat

def Storage.view (q : Storage) (s : ReleaseMachine.State) : ReleaseMachine.State :=
  {s with banks := q.table.view, remaining := q.remaining}

def observe (s : ReleaseMachine.State) (out : Option (α × Storage)) :=
  out.map fun (v,q) => (v,q.view s)

def install (q : Storage) (out : Option (α × Table)) : Option (α × Storage) :=
  out.map fun (v,table) => (v,{q with table})

private theorem observe_install (q : Storage) (s : ReleaseMachine.State) (out : Option (α × Table)) :
    observe s (install q out) =
      (out.map (fun (v,t) => (v,t.view))).map
        (fun (v,bs) => (v,{s with banks := bs, remaining := q.remaining})) := by
  cases out <;> rfl

def Storage.push (q : Storage) (id : Nat) (ow : Bool) (v : Bytes) :=
  install q (q.table.push id ow v)

def Storage.pop (q : Storage) (id : Nat) (front : Bool) :=
  install q (q.table.pop id front)

theorem push_sim (q : Storage) (s : ReleaseMachine.State) (id : Nat) (ow : Bool) (v : Bytes)
    (valid : q.table.valid) :
    observe s (q.push id ow v) = ReleaseMachine.push id ow v (q.view s) := by
  rw [Storage.push, observe_install, table_push _ _ _ _ valid]
  cases found : q.table.view[id]? with
  | none =>
    simp [updateView,ReleaseMachine.push,ReleaseMachine.bank,Storage.view,StateT.bind,bind,found]
  | some b =>
    cases out : BankStorage.push b.shape ow v b.values <;>
      simp [updateView,ReleaseMachine.push,ReleaseMachine.bank,Storage.view,StateT.bind,bind,found,out,
        ReleaseMachine.setBank] <;> rfl

theorem replace_sim (q : Storage) (s : ReleaseMachine.State) (id age : Nat) (x : Bytes)
    (valid : q.table.valid) :
    observe s (install q (q.table.replace id age x)) = ReleaseMachine.replace id age x (q.view s) := by
  rw [observe_install, table_replace _ _ _ _ valid]
  cases found : q.table.view[id]? with
  | none => simp [updateView,ReleaseMachine.replace,ReleaseMachine.bank,Storage.view,StateT.bind,bind,found]
  | some b =>
    by_cases ok : age<b.values.length ∧ b.shape.accepts x <;>
      simp [updateView,ReleaseMachine.replace,ReleaseMachine.bank,ReleaseMachine.setBank,Storage.view,
        StateT.bind,bind,guard,found,ok] <;> rfl

theorem pop_sim (q : Storage) (s : ReleaseMachine.State) (id : Nat) (front : Bool)
    (valid : q.table.valid) :
    observe s (q.pop id front) = ReleaseMachine.pop id front (q.view s) := by
  rw [Storage.pop, observe_install, table_pop _ _ _ valid]
  cases found : q.table.view[id]? with
  | none =>
    simp [updateView,ReleaseMachine.pop,ReleaseMachine.bank,Storage.view,StateT.bind,bind,found]
  | some b =>
    cases out : BankStorage.pop b.values front <;>
      simp [updateView,ReleaseMachine.pop,ReleaseMachine.bank,Storage.view,StateT.bind,bind,found,out,
        ReleaseMachine.setBank] <;> rfl

def Storage.peek (q : Storage) (id age : Nat) := (q.table.peek id age).map (·,q)

theorem peek_sim (q : Storage) (s : ReleaseMachine.State) (id age : Nat) (valid : q.table.valid) :
    observe s (q.peek id age) = ReleaseMachine.peek id age (q.view s) := by
  rw [Storage.peek,table_peek _ _ _ valid]
  cases found : q.table.view[id]? with
  | none => simp [observe,Storage.view,ReleaseMachine.peek,ReleaseMachine.bank,StateT.bind,bind,found]
  | some b =>
    cases out : BankStorage.peek b.values age <;>
      simp [observe,Storage.view,ReleaseMachine.peek,ReleaseMachine.bank,StateT.bind,bind,found,out] <;> rfl

def Storage.pay (q : Storage) (n : Nat) : Option Storage :=
  if n ≤ q.remaining then some {q with remaining := q.remaining-n} else none

def Storage.read (q : Storage) (id age : Nat) : Option (Bytes × Storage) := do
  let v ← q.table.peek id age
  return (v,← q.pay (units v.length))

theorem read_sim (q : Storage) (s : ReleaseMachine.State) (id age : Nat) (valid : q.table.valid) :
    observe s (q.read id age) = ReleaseMachine.readBank id age (q.view s) := by
  have peek := peek_sim q s id age valid
  unfold ReleaseMachine.readBank Storage.read
  change _ = (ReleaseMachine.peek id age (q.view s)).bind _
  rw [←peek]
  cases found : q.table.peek id age with
  | none => simp [Storage.peek,observe,found]
  | some v =>
    by_cases enough : units v.length ≤ q.remaining <;>
      simp [Storage.peek,observe,found,Storage.pay,ReleaseMachine.debit,Storage.view,enough,
        bind, StateT.bind] <;> rfl

/-- ROLL first pays the value read, then the physical byte movement tariff.
A failed second debit publishes neither the shift nor a truncated bank. -/
def Storage.stackAt (q : Storage) (age : Nat) (remove : Bool) : Option (Bytes × Storage) := do
  let (v,paid) ← q.read 0 age
  if !remove then return (v,paid)
  let d ← paid.table.banks[0]?
  let paid ← paid.pay (age*units d.shape.stride)
  install paid (paid.table.takeAt 0 age)

theorem stackAt_sim (q : Storage) (s : ReleaseMachine.State) (age : Nat) (remove : Bool)
    (valid : q.table.valid) :
    observe s (q.stackAt age remove) = ReleaseMachine.stackAt age remove (q.view s) := by
  have read := read_sim q s 0 age valid
  unfold Storage.stackAt ReleaseMachine.stackAt
  change _ = (ReleaseMachine.readBank 0 age (q.view s)).bind _
  rw [←read]
  unfold Storage.read
  cases found : q.table.banks[0]? with
  | none =>
    have nr : q.table.peek 0 age = none := by simp [Table.peek,found]
    simp [nr, observe]
  | some d =>
    have slot : q.table.view[0]? = some (d.view q.table.arena) := by simp [Table.view,found]
    have value := table_peek q.table 0 age valid
    rw [slot,Option.bind_some] at value
    cases pv : BankStorage.peek (d.view q.table.arena).values age with
    | none => rw [pv] at value; simp [value,observe]
    | some v =>
      rw [pv] at value
      by_cases a : units v.length ≤ q.remaining
      · let paid : Storage := {q with remaining := q.remaining - units v.length}
        have first : q.pay (units v.length) = some paid := by simp [Storage.pay,a,paid]
        cases remove with
        | false => simp [value,first,observe]; rfl
        | true =>
          by_cases b : age*units d.shape.stride ≤ paid.remaining
          · have take := table_takeAt q.table 0 age valid
            rw [updateView,slot] at take
            simp [pv] at take
            obtain ⟨got,after,takeOK,hv,afterEq⟩ := take
            subst got
            have funded : age*units d.shape.stride ≤ q.remaining-units v.length := b
            have shape : (d.view q.table.arena).shape = d.shape := rfl
            simp [value, Storage.pay, a, observe, Storage.view, ReleaseMachine.bank, StateT.bind,bind,
              slot, ReleaseMachine.debit,ReleaseMachine.setBank,shape,funded,found,takeOK,install,afterEq]
            rfl
          · have short : ¬age*units d.shape.stride ≤ q.remaining-units v.length := b
            have shape : (d.view q.table.arena).shape = d.shape := rfl
            simp [value,Storage.pay,a,observe,Storage.view,ReleaseMachine.bank,StateT.bind,bind,
              slot,ReleaseMachine.debit,shape,short,found]
      · simp [value,Storage.pay,a,observe]

end RegScript.CSource.DeclaredBanks
