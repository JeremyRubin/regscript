import RegScript.Verifier.Source.Workspace

namespace RegScript.CSource.Workspace
open RestrictedC.Verifier RestrictedC.Verifier.Workspace

/-- The resident constructor has a single allocation. A non-null result
carries the number of bytes requested. Its payload is still arbitrary. -/
inductive Value where
  | num (n : Nat)
  | null
  | base (bytes : Nat)
  | external
  | table
  | cell (id : Nat)
  deriving Repr, DecidableEq

def Value.truth : Value → Bool
  | .null | .num 0 => false
  | _ => true

abbrev Store := List (String × Value)

/-- Keep one binding per initialized field across successive writes. -/
def writeField (name : String) (value : Value) : Store → Store
  | [] => [(name,value)]
  | (key,old) :: rest =>
    if name = key then (key,value) :: rest else (key,old) :: writeField name value rest

theorem lookup_writeField (fields : Store) (name key : String) (value : Value) :
    (writeField name value fields).lookup key =
      if key = name then some value else fields.lookup key := by
  induction fields with
  | nil => simp [writeField,List.lookup]; grind
  | cons p rest ih =>
    obtain ⟨k,v⟩ := p
    rw [writeField]
    split <;> simp only [List.lookup] <;> grind

structure State where
  params : Store
  locals : Store := []
  fields : Store := []
  deriving Repr

def parameters (fn : Program) (args : List Value) : Option State := do
  guard (fn.params.length = args.length)
  return {params := (fn.params.map Binding.name).zip args}

def initialFields (slots : Nat) : Store :=
  [("external",.null), ("external_state",.null), ("error",.num 0),
   ("resident_slots",.num slots), ("cell_width",.num 520), ("overflow_capacity",.num 0),
   ("overflow",.null)]

structure Allocator where
  header : Nat
  malloc : Nat → Bool

private def enum : String → Option Value
  | "RS_REGISTERS" => some (.num registerCount)
  | "RS_STACK_LIMIT" => some (.num stackLimit)
  | "RS_VALUE_BYTES" => some (.num valueBytes)
  | name => (errors.idxOf? name).map Value.num

private def unsigned (ty : Ty) (n : Nat) : Option Value :=
  match ty with
  | "unsigned int" | "RsWorkspaceError" => some (.num (n % 2^32))
  | "size_t" | "unsigned long" => some (.num (n % 2^64))
  | _ => none

def convertValue : Cast → Ty → Value → Option Value
  | .integral,ty,.num n => unsigned ty n
  | .truth,"_Bool",v => some (.num v.truth.toNat)
  | .bit,_,.base n => some (.base n)
  | .bit,_,.null | .nullPtr,_,.null => some .null
  | .unqual,"RsWorkspaceError",.num n => some (.num n)
  | _,_,_ => none

private def binary (op ty : String) (x y : Value) : Option Value := do
  let .num a := x | none
  let .num b := y | none
  match op with
  | "+" =>
    if ty = "int" then
      guard (a + b < 2^31)
      return .num (a + b)
    else unsigned ty (a + b)
  | "-" =>
    guard (ty = "unsigned int")
    unsigned ty (a + 2^32 - b % 2^32)
  | "*" => unsigned ty (a * b)
  | ">" => return .num (decide (a > b)).toNat
  | ">=" => return .num (decide (a ≥ b)).toNat
  | "<=" => return .num (decide (a ≤ b)).toNat
  | "==" => return .num (a == b).toNat
  | _ => none

/-- Resolve the live object first. An uninitialized field or local
cannot supply an operand. Null is a value, distinct from a stuck read. -/
private def load (s : State) : Expr → Option Value
  | .param name _ => s.params.lookup name
  | .var name _ => s.locals.lookup name
  | .arrow field _ (.load ref) => do
    let .base _ ← load s ref | none
    s.fields.lookup field
  | _ => none

def eval (a : Allocator) (s : State) : Expr → Option Value
  | .num n _ => some (.num n)
  | .enumVal name => enum name
  | .null => some .null
  | .load e => load s e
  | .convert .unqual ty e => do convertValue .unqual ty (← load s e)
  | .convert kind ty e | .cast kind ty e => do convertValue kind ty (← eval a s e)
  | .op op ty x y => do binary op ty (← eval a s x) (← eval a s y)
  | .cond _ test pos neg => do
    if (← eval a s test).truth then eval a s pos else eval a s neg
  | .unary "!" "int" e => do return .num (!(← eval a s e).truth).toNat
  | .sizeOfTy "RsWorkspace" => some (.num a.header)
  | .call "void *" (.convert .function _ (.fn "malloc" _)) [size] => do
    let .num n ← eval a s size | none
    return if a.malloc n then .base n else .null
  | _ => none

inductive Flow where
  | next (state : State)
  | returned (value : Value) (state : State)
  deriving Repr

mutual
  def execute (a : Allocator) (s : State) : Stmt → Option Flow
    | .absent => some (.next s)
    | .block xs => sequence a s xs
    | .ret x => do return .returned (← eval a s x) s
    | .declare [⟨name,_,some x,none,false⟩] => do
      let value ← eval a s x
      return .next {s with locals := (name,value) :: s.locals}
    | .eval (.op "=" _ (.var name _) rhs) => do
      guard (s.locals.lookup name).isSome
      let value ← eval a s rhs
      return .next {s with locals := (name,value) :: s.locals}
    | .eval (.op "=" _ (.arrow field _ base) rhs) => do
      let .base _ ← eval a s base | none
      let value ← eval a s rhs
      return .next {s with fields := writeField field value s.fields}
    | .branch test pos neg => do
      if (← eval a s test).truth then execute a s pos else execute a s neg
    | _ => none
  def sequence (a : Allocator) (s : State) : List Stmt → Option Flow
    | [] => some (.next s)
    | x :: xs => do
      match ← execute a s x with
      | .next t => sequence a t xs
      | .returned value t => return .returned value t
end

end RegScript.CSource.Workspace
