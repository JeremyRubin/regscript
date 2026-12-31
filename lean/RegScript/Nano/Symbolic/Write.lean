import RegScript.Nano.Symbolic.State

namespace RegScript.NanoBase.Symbolic
open Std.Tactic.BVDecide

variable {args : List UInt8} {env : BVExpr.Assignment} {ctx : VM.Context} {s : State} {t : ReleaseMachine.State}

def accepts (shape : BankStorage.Shape) (v : Value) : Bool :=
  v.length ≤ shape.width && (shape.isVariable || v.length == shape.width)

theorem accepts_eq (shape : BankStorage.Shape) (v : Value) :
    shape.accepts (readValue env v) = accepts shape v := by
  simp only [BankStorage.Shape.accepts,readValue,List.length_map,accepts]

def setBank (id : Nat) (b : Bank) (s : State) : State :=
  {s with banks := s.banks.set id b}

theorem setBank_eq (id : Nat) (b : Bank) (h : RepresentsCode env ctx args s t) :
    RepresentsCode env ctx args (setBank id b s) {t with banks := t.banks.set id (b.read env)} := by
  refine {h with banks := ?_}
  simp only [setBank,List.map_set,h.banks]

def push (id : Nat) (overwrite : Bool) (v : Value) (s : State) : Paths State :=
  match s.banks[id]? with
  | none => .reject
  | some b =>
    if accepts b.shape v && (overwrite || b.values.length < b.shape.capacity) then
      let keep := if b.values.length < b.shape.capacity then b.values else b.values.drop 1
      .done (setBank id {b with values := keep ++ [v]} s)
    else .reject

theorem push_eq (id : Nat) (overwrite : Bool) (v : Value) (h : RepresentsCode env ctx args s t) :
    Option.Rel (RepresentsCode env ctx args) ((push id overwrite v s).eval env)
      ((ReleaseMachine.push id overwrite (readValue env v) t).map Prod.snd) := by
  simp only [push,ReleaseMachine.push,bind,StateT.bind,bank_eq id h]
  cases s.banks[id]? with
  | none => exact .none
  | some b =>
    simp only [Option.map_some,Option.bind_some,Bank.read,BankStorage.push,guard,accepts_eq,
      List.length_map]
    split
    · have result := setBank_eq id {b with values :=
        (if b.values.length < b.shape.capacity then b.values else b.values.drop 1) ++ [v]} h
      simp only [Bank.read,List.map_append,List.map_cons,List.map_nil] at result
      split <;> simp_all only [↓reduceIte,List.map_drop] <;> exact .some result
    · exact .none

def write (dst : Nat) (v : Value) (s : State) : Paths State :=
  if dst = 15 then push 0 false v s
  else if dst < 15 ∧ v.length ≤ 520 then
    .done {s with registers := fun r => if r.val = dst then v else s.registers r}
  else .reject

theorem write_eq (dst : Nat) (v : Value) (h : RepresentsCode env ctx args s t) :
    Option.Rel (RepresentsCode env ctx args) ((write dst v s).eval env)
      ((ReleaseMachine.write dst (readValue env v) t).map Prod.snd) := by
  unfold write ReleaseMachine.write
  split
  · exact push_eq _ _ _ h
  have len : (readValue env v).length = v.length := List.length_map _
  simp only [guard,len]
  split
  · apply Option.Rel.some
    refine {h with registers := ?_}
    intro r
    dsimp only
    split
    · rfl
    · exact h.registers r
  · exact .none

def writeChecked (dst : Nat) (out : Option Checked) (s : State) : Paths State := do
  write dst (← Paths.check out) s

theorem writeChecked_eq (dst : Nat) (out : Option Checked) (h : RepresentsCode env ctx args s t) :
    Option.Rel (RepresentsCode env ctx args) ((writeChecked dst out s).eval env)
      ((out.bind (Checked.eval env)).bind fun v =>
        (ReleaseMachine.write dst v t).map Prod.snd) := by
  rw [← Paths.check_eq]
  unfold writeChecked
  rw [Paths.eval_bind]
  cases (Paths.check out).eval env with
  | none => exact .none
  | some v => exact write_eq dst v h

def services : Calls.Services State where
  debit := debit
  dispatch := dispatch
  peek := peek
  move := move
  write := write
  restore := restore

def readSource (os : List Nat) (sel : UInt8) (s : State) : Paths (Value × State) :=
  match source os sel s with
  | none => .reject
  | some v => .done (v,s)

theorem readSource_eq (os : List Nat) (sel : UInt8) (h : RepresentsCode env ctx args s t) :
    Option.Rel (fun a b => readValue env a.1 = b.1 ∧ RepresentsCode env ctx args a.2 b.2)
      ((readSource os sel s).eval env) (ReleaseMachine.source os.head? sel t) := by
  rw [source_eq os sel h]
  unfold readSource
  cases source os sel s with
  | none => exact .none
  | some v => exact .some ⟨rfl,h⟩

end RegScript.NanoBase.Symbolic
