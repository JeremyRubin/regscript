import RegScript.Zstd.Recovery

/-! Execute the fragment of the typed C tree used by read_prefix.
A non-null pointer names a backed span. The Input and tape output
are distinct writable objects, and span lengths fit size_t. -/
namespace RegScript.Zstd.Prefix
open WordEncoding (Byte)
open RestrictedC (runInput)
open RestrictedC.Verifier (Expr Stmt Program)

abbrev Pointer := Option (List Byte)

/-- Only a positive return makes the two output objects observable. -/
structure Parsed where
  size : Nat
  tape : Pointer
  payload : List Byte

/-- The outer option tracks defined execution. An inner none is the
decoder's explicit zero return, including on a null input pointer. -/
abbrev Reply := Option (Option Parsed)

structure State where
  input : Pointer
  tag : Option Pointer := none
  p : Option Pointer := none
  tape : Option Pointer := none
  size : Option Nat := none
  bits : Option Nat := none

def pointer (s : State) : Expr → Option Pointer
  | .load (.arrow "p" "const uint8_t *" (.load (.param "in" "Input *"))) => some s.input
  | .load (.var "tag" "const uint8_t *") => s.tag
  | .load (.var "p" "const uint8_t *") => s.p
  | .load (.unary "*" "const uint8_t *" (.load (.param "tape" "const uint8_t **"))) => s.tape
  | _ => none

private def little (name : String) (p : Pointer) : Option Nat :=
  match name,p with
  | "le16", some (a :: b :: _) => some (Native.le16 a.toNat b.toNat)
  | "le32", some (a :: b :: c :: d :: _) =>
    some (Native.le32 a.toNat b.toNat c.toNat d.toNat)
  | _,_ => none

/-- Reject arithmetic that would wrap, even at an unsigned operation.
size_t conversions here only widen a nonnegative int or unsigned int. -/
def checked (width n : Nat) : Option Nat := if n < 2^width then some n else none

def word (s : State) : Expr → Option Nat
  | .num n "int" => checked 31 n
  | .num n "unsigned int" => checked 32 n
  | .enumVal "MAX_BYTES" => some Native.maximum
  | .enumVal "SLOTS" => some Native.slots
  | .enumVal "PAGE" => some Native.page
  | .load (.arrow "n" "size_t" (.load (.param "in" "Input *"))) =>
    return (← s.input).length
  | .load (.var "size" "unsigned int") => s.size
  | .load (.var "bits" "unsigned int") => s.bits
  | .convert .unqual "uint8_t" (.unary "*" "const uint8_t" p) => do
    let some bytes ← pointer s p | none
    return (← bytes.head?).toNat
  | .convert .unqual "uint8_t" (.index "const uint8_t" p i) => do
    let some bytes ← pointer s p | none
    return (← bytes[← word s i]?).toNat
  | .convert .integral "int" x => do checked 31 (← word s x)
  | .convert .integral "unsigned int" x => do checked 32 (← word s x)
  | .convert .integral "size_t" x => word s x
  | .call "uint32_t" (.convert .function "uint32_t (*)(const uint8_t *)"
      (.fn name "uint32_t (const uint8_t *)")) [p] => do
    little name (← pointer s p)
  | .op "==" "int" x y => return (decide ((← word s x) = (← word s y))).toNat
  | .cond "int" c x y | .cond "uint32_t" c x y | .cond "unsigned int" c x y => do
    if (← word s c) = 0 then word s y else word s x
  | .op "*" "int" x y => do checked 31 ((← word s x) * (← word s y))
  | .op "*" "unsigned int" x y => do checked 32 ((← word s x) * (← word s y))
  | .op "+" "unsigned int" x y => do checked 32 ((← word s x) + (← word s y))
  | .op "-" "unsigned int" x y => do
    let a ← word s x
    let b ← word s y
    guard (b ≤ a)
    return a - b
  | .op "/" "unsigned int" x y => do
    let a ← word s x
    let b ← word s y
    guard (b ≠ 0)
    return a / b
  | .op "%" "unsigned int" x y => do
    let a ← word s x
    let b ← word s y
    guard (b ≠ 0)
    return a % b
  | .op ">>" "int" x y => do
    let a ← word s x
    let b ← word s y
    guard (b < 32)
    return a >>> b
  | _ => none

/-- Select only the demanded operand. An invalid byte load is a
failed execution even if the intended branch would return zero. -/
def branch (s : State) (yes no : Reply) : Expr → Reply
  | .op "||" "int" x y => branch s yes (branch s yes no y) x
  | .op "&&" "int" x y => branch s (branch s yes no y) no x
  | .unary "!" "int" x => branch s no yes x
  | .op ">=" "int" x y => do if (← word s x) ≥ (← word s y) then yes else no
  | .op ">" "int" x y => do if (← word s x) > (← word s y) then yes else no
  | .op "<" "int" x y => do if (← word s x) < (← word s y) then yes else no
  | x => do
    if x.ty = "const uint8_t *" then
      if (← pointer s x).isSome then yes else no
    else if (← word s x) = 0 then no else yes

/-- Rebase each cursor at the beginning of its remaining input. -/
def consume (bytes : List Byte) (n : Nat) : Pointer × List Byte :=
  match runInput n Native.inputOps 0 bytes.length none with
  | none => (none,bytes)
  | some (p,next,_) => (some ((bytes.drop p).take n),bytes.drop next)

def assign (s : State) (store : State → Pointer → State) (next : State → Reply) : Expr → Reply
  | .convert .nullPtr "const uint8_t *" .null => next (store s none)
  | .call "const uint8_t *" (.convert .function "const uint8_t *(*)(Input *, size_t)"
      (.fn "take" "const uint8_t *(Input *, size_t)")) [.load (.param "in" "Input *"),count] => do
    let (p,tail) := consume (← s.input) (← word s count)
    next (store {s with input := some tail} p)
  | _ => none

mutual
  def execute (s : State) (next : State → Reply) : Stmt → Reply
    | .absent => next s
    | .block xs => sequence s next xs
    | .branch c y n => branch s (execute s next y) (execute s next n) c
    | .declare [⟨"tag","const uint8_t *",some x,none,false⟩] =>
      assign s (fun t p => {t with tag := some p}) next x
    | .declare [⟨"p","const uint8_t *",some x,none,false⟩] =>
      assign s (fun t p => {t with p := some p}) next x
    | .declare [⟨"bits","unsigned int",some x,none,false⟩] => do
      next {s with bits := some (← word s x)}
    | .declare [⟨"size","unsigned int",some x,none,false⟩]
    | .eval (.op "=" "unsigned int" (.var "size" "unsigned int") x) => do
      next {s with size := some (← word s x)}
    | .eval (.op "=" "const uint8_t *"
        (.unary "*" "const uint8_t *" (.load (.param "tape" "const uint8_t **"))) x) =>
      assign s (fun t p => {t with tape := some p}) next x
    | .ret x => do
      let size ← word s x
      if size = 0 then return none
      return some ⟨size,← s.tape,← s.input⟩
    | _ => none

  def sequence (s : State) (next : State → Reply) : List Stmt → Reply
    | [] => next s
    | x :: xs => execute s (fun t => sequence t next xs) x
end

def run (input : Pointer) : Program → Reply
  | ⟨"read_prefix","unsigned int","static ",
      [⟨"in","Input *",none,none,false⟩,⟨"tape","const uint8_t **",none,none,false⟩],body⟩ =>
    execute {input} (fun _ => none) body
  | _ => none

def imported :=
  (Recovery.imports.find? (fun x => x.program.name == "read_prefix")).get (by rfl)

end RegScript.Zstd.Prefix
