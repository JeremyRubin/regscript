import RegScript.Nano.Symbolic.Write

namespace RegScript.NanoBase.Symbolic
open Std.Tactic.BVDecide

variable {env : BVExpr.Assignment} {ctx : VM.Context} {s : State} {t : ReleaseMachine.State}

def pushFront (id : Nat) (v : Value) (s : State) : Paths State :=
  match s.banks[id]? with
  | none => .reject
  | some b =>
    if b.values.length < b.shape.capacity ∧ accepts b.shape v then
      .done (setBank id {b with values := v::b.values} s)
    else .reject

theorem pushFront_eq (id : Nat) (v : Value) (h : Represents env ctx s t) :
    Option.Rel (Represents env ctx) ((pushFront id v s).eval env)
      ((ReleaseMachine.pushFront id (readValue env v) t).map Prod.snd) := by
  simp only [pushFront,ReleaseMachine.pushFront,bind,StateT.bind,bank_eq id h]
  cases s.banks[id]? with
  | none => exact .none
  | some b =>
    simp only [Option.map_some,Option.bind_some,Bank.read,List.length_map,accepts_eq,guard]
    split
    · exact .some (setBank_eq id {b with values := v::b.values} h)
    · exact .none

def replace (id age : Nat) (v : Value) (s : State) : Paths State :=
  match s.banks[id]? with
  | none => .reject
  | some b =>
    if age < b.values.length ∧ accepts b.shape v then
      .done (setBank id {b with values := b.values.set (b.values.length-1-age) v} s)
    else .reject

theorem replace_eq (id age : Nat) (v : Value) (h : Represents env ctx s t) :
    Option.Rel (Represents env ctx) ((replace id age v s).eval env)
      ((ReleaseMachine.replace id age (readValue env v) t).map Prod.snd) := by
  simp only [replace,ReleaseMachine.replace,bind,StateT.bind,bank_eq id h]
  cases s.banks[id]? with
  | none => exact .none
  | some b =>
    simp only [Option.map_some,Option.bind_some,Bank.read,List.length_map,accepts_eq,guard]
    split
    · have result := setBank_eq id {b with values := b.values.set (b.values.length-1-age) v} h
      simp only [Bank.read,List.map_set] at result
      exact .some result
    · exact .none

def pop (id : Nat) (front : Bool) (s : State) : Paths (Value × State) :=
  match s.banks[id]? with
  | none => .reject
  | some b =>
    let removed := if front then b.values.head?.map (·,b.values.drop 1)
      else b.values.getLast?.map (·,b.values.dropLast)
    match removed with
    | none => .reject
    | some (v,rest) => .done (v,setBank id {b with values := rest} s)

theorem pop_eq (id : Nat) (front : Bool) (h : Represents env ctx s t) :
    Option.Rel (fun a b => readValue env a.1 = b.1 ∧ Represents env ctx a.2 b.2)
      ((pop id front s).eval env) (ReleaseMachine.pop id front t) := by
  simp only [pop,ReleaseMachine.pop,bind,StateT.bind,bank_eq id h]
  cases s.banks[id]? with
  | none => exact .none
  | some b =>
    simp only [Option.map_some,Option.bind_some,Bank.read,BankStorage.pop]
    cases front with
    | true =>
      simp only [↓reduceIte,List.head?_map]
      cases b.values.head? with
      | none => exact .none
      | some v =>
        have result := setBank_eq id {b with values := b.values.drop 1} h
        simp only [Bank.read,List.map_drop] at result
        exact .some ⟨rfl,result⟩
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,List.getLast?_map]
      cases b.values.getLast? with
      | none => exact .none
      | some v =>
        have result := setBank_eq id {b with values := b.values.dropLast} h
        simp only [Bank.read,List.map_dropLast] at result
        exact .some ⟨rfl,result⟩

def readBank (id age : Nat) (s : State) : Paths (Value × State) :=
  match peek id age s with
  | none => .reject
  | some v => do return (v,← debit (VM.units v.length) s)

theorem readBank_eq (id age : Nat) (h : Represents env ctx s t) :
    Option.Rel (fun a b => readValue env a.1 = b.1 ∧ Represents env ctx a.2 b.2)
      ((readBank id age s).eval env) (ReleaseMachine.readBank id age t) := by
  simp only [readBank,ReleaseMachine.readBank,bind,StateT.bind,peek_eq id age h]
  cases peek id age s with
  | none => exact .none
  | some v =>
    have paid := debit_eq (VM.units v.length) h
    simp only [Option.map_some,Option.bind_some,readValue,List.length_map,
      ReleaseMachine.debit] at paid ⊢
    rw [show ∀ (x : Paths State) (f : State → Paths (Value × State)),
      (Paths.bind x f).eval env = (x.eval env).bind (fun a => (f a).eval env) from Paths.eval_bind env]
    cases hd : (debit (VM.units v.length) s).eval env <;>
      rw [hd] at paid <;> split at paid <;> simp_all only [↓reduceIte, Option.map_some,
        Option.map_none, Option.bind_some, Option.bind_none] <;> cases paid
    · exact .none
    · rename_i rep; exact .some ⟨rfl,rep⟩

end RegScript.NanoBase.Symbolic
