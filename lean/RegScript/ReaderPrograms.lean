import Std

/-! Two small C programs. A scalar expression can only mention variables
in its scope. The only memory operations are a counted reader step and a
choice of one or two bytes at a tape offset. Arithmetic uses naturals on
the inputs for which the caller proves the operations are in range. -/
namespace RegScript.RestrictedC

inductive Op where
  | sub | mul | div | band | shl | shr

inductive Comparison where
  | lt | gt | eq | ne

inductive Scalar (α : Type) where
  | lit (n : Nat)
  | var (v : α)
  | bin (op : Op) (left right : Scalar α)
  | to32 (value : Scalar α)

inductive Test (α : Type) where
  | cmp (op : Comparison) (left right : Scalar α)
  | both (left right : Test α)

def Scalar.eval (env : α → Nat) : Scalar α → Nat
  | .lit n => n
  | .var v => env v
  | .to32 e => e.eval env
  | .bin op l r =>
    let x := l.eval env
    let y := r.eval env
    match op with
    | .sub => x - y
    | .mul => x * y
    | .div => x / y
    | .band => x &&& y
    | .shl => x <<< y
    | .shr => x >>> y

def Comparison.test (op : Comparison) (x y : Nat) : Bool :=
  match op with
  | .lt => decide (x < y)
  | .gt => decide (x > y)
  | .eq => decide (x = y)
  | .ne => decide (x ≠ y)

def Test.eval (env : α → Nat) : Test α → Bool
  | .both l r => l.eval env && r.eval env
  | .cmp op l r => op.test (l.eval env) (r.eval env)

inductive PageArg where | page | slots
inductive Field where | bit | word
inductive Load where | byte | le16

structure SlotProgram where
  direct : Test PageArg
  early : Scalar PageArg
  bit : Scalar PageArg
  offset : Scalar Unit
  condition : Test Unit
  yes : Load
  no : Load
  result : Scalar Field

def pageSlot : SlotProgram where
  direct := .cmp .lt (.var .page) (.var .slots)
  early := .var .page
  bit := .bin .mul (.bin .sub (.var .page) (.var .slots)) (.lit 6)
  offset := .bin .div (.var ()) (.lit 8)
  condition := .cmp .gt (.bin .band (.var ()) (.lit 7)) (.lit 2)
  yes := .le16
  no := .byte
  result := .bin .band (.bin .shr (.var .word) (.bin .band (.var .bit) (.lit 7))) (.lit 63)

/-- Make the selected load observable even if a mask discards its high byte. -/
inductive Access where
  | done (value : Nat)
  | read (bit offset : Nat) (width : Load)

def SlotProgram.access (p : SlotProgram) (slots page : Nat) : Access :=
  let args : PageArg → Nat := fun | .page => page | .slots => slots
  if p.direct.eval args then .done (p.early.eval args) else
    let bit := p.bit.eval args
    .read bit (p.offset.eval fun _ => bit) (if p.condition.eval (fun _ => bit) then p.yes else p.no)

def SlotProgram.run (p : SlotProgram) (slots : Nat) (load : Load → Nat → Nat) (page : Nat) : Nat :=
  match p.access slots page with
  | .done n => n
  | .read bit offset width =>
    let word := load width offset
    p.result.eval fun | .bit => bit | .word => word

inductive Digit where | shift | byte

/-- Every iteration starts with a checked byte read. Falling off the
end of a conditional continues the loop. Only success writes *out. -/
inductive Body where
  | rejectIf (test : Test Digit) (next : Body)
  | insert (bits : Scalar Digit) (next : Body)
  | whenTrue (test : Test Digit) (body : Body)
  | accept

structure ReaderProgram where
  initial : Nat
  first : Nat
  last : Nat
  step : Nat
  body : Body

def uleb32 : ReaderProgram where
  initial := 0
  first := 0
  last := 28
  step := 7
  body :=
    .rejectIf (.both (.cmp .eq (.var .shift) (.lit 28)) (.cmp .gt (.var .byte) (.lit 15))) <|
    .insert (.bin .shl (.to32 (.bin .band (.var .byte) (.lit 127))) (.var .shift)) <|
    .whenTrue (.cmp .lt (.var .byte) (.lit 128)) <|
    .rejectIf (.both (.cmp .ne (.var .shift) (.lit 0)) (.cmp .eq (.var .byte) (.lit 0))) <|
    .accept

/-- The wire parser and the physical cursor supply different results on
exit. Both evaluate exactly the same guards and accumulator updates. -/
def Body.eval (shift byte : Nat) (failure : α) (accept again : Nat → α) : Body → Nat → α
  | .accept, acc => accept acc
  | .rejectIf t next, acc =>
    if t.eval (fun | .shift => shift | .byte => byte) then failure else
      next.eval shift byte failure accept again acc
  | .insert e next, acc =>
    let bits := e.eval (fun | .shift => shift | .byte => byte)
    next.eval shift byte failure accept again (acc ||| bits)
  | .whenTrue t body, acc =>
    if t.eval (fun | .shift => shift | .byte => byte) then
      body.eval shift byte failure accept again acc
    else again acc

def ReaderProgram.loop (p : ReaderProgram) :
    Nat → Nat → Nat → List (Fin 256) → Option (Nat × List (Fin 256))
  | 0, _, _, _ | _, _, _, [] => none
  | fuel+1, shift, acc, b::rest =>
    p.body.eval shift b.val none (fun n => some (n,rest))
      (fun n => p.loop fuel (shift+p.step) n rest) acc

def ReaderProgram.run (p : ReaderProgram) :=
  p.loop ((p.last - p.first) / p.step + 1) p.first p.initial

end RegScript.RestrictedC
