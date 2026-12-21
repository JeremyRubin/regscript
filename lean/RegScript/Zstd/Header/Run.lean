import RegScript.Zstd.Prefix.Run

/-! A header and its output word are distinct writable objects. The
input is a backed span, with the unread suffix starting at h.next. -/
namespace RegScript.Zstd.Header
open RestrictedC (CursorOp runInput)
open RestrictedC.Verifier (Expr Stmt Program)
open Prefix (checked)

abbrev Ops := List (CursorOp .input)

/-- A false return still exposes the cursor and buffered bits. The inner
option records a write through value. The outer option tracks execution. -/
abbrev Reply := Option (Bool × Option Nat × Header)

private structure State where
  h : Header
  value : Option Nat := none
  ptr : Option (Option Nat) := none

private def shl (x n : Nat) : Option Nat := do
  guard (n < 32)
  checked 32 (x <<< n)

private def sub (x n : Nat) : Option Nat := do
  guard (n ≤ x)
  return x - n

section
variable (input : ByteArray) (width : Nat) (ops : Ops)

private def word (s : State) : Expr → Option Nat
  | .num n "int" => checked 31 n
  | .num n "unsigned int" => checked 32 n
  | .load (.param "width" "unsigned int") => some width
  | .load (.arrow "bits" "unsigned int" (.load (.param "h" "Header *"))) => some s.h.bits
  | .load (.arrow "available" "unsigned int" (.load (.param "h" "Header *"))) =>
    some s.h.available
  | .convert .unqual "uint8_t" (.unary "*" "const uint8_t"
      (.load (.var "next" "const uint8_t *"))) => do
    let some p ← s.ptr | none
    return (← input[p]?).toNat
  | .convert .integral "size_t" x => word s x
  | .convert .integral "unsigned int" x | .cast .integral "unsigned int" x => do
    checked 32 (← word s x)
  | .op "<<" "unsigned int" x y => do shl (← word s x) (← word s y)
  | .op "-" "unsigned int" x y => do sub (← word s x) (← word s y)
  | .op "&" "unsigned int" x y => return (← word s x) &&& (← word s y)
  | _ => none

private def branch (s : State) (yes no : Reply) : Expr → Reply
  | .op "<" "int" x y => do
    if (← word input width s x) < (← word input width s y) then yes else no
  | .unary "!" "int" (.load (.var "next" "const uint8_t *")) => do
    if (← s.ptr).isSome then no else yes
  | _ => none

private def assign (s : State) : Expr → Option State
  | .op "=" "unsigned int" (.unary "*" "unsigned int"
      (.load (.param "value" "unsigned int *"))) x => do
    guard s.value.isNone
    return {s with value := some (← word input width s x)}
  | .update "|=" "unsigned int" "unsigned int"
      (.arrow "bits" "unsigned int" (.load (.param "h" "Header *"))) x => do
    return {s with h.bits := s.h.bits ||| (← word input width s x)}
  | .update "+=" "unsigned int" "unsigned int"
      (.arrow "available" "unsigned int" (.load (.param "h" "Header *"))) x => do
    let n ← checked 32 (s.h.available + (← word input width s x))
    return {s with h.available := n}
  | .update ">>=" "unsigned int" "unsigned int"
      (.arrow "bits" "unsigned int" (.load (.param "h" "Header *"))) x => do
    let n ← word input width s x
    guard (n < 32)
    return {s with h.bits := s.h.bits >>> n}
  | .update "-=" "unsigned int" "unsigned int"
      (.arrow "available" "unsigned int" (.load (.param "h" "Header *"))) x => do
    let n ← sub s.h.available (← word input width s x)
    return {s with h.available := n}
  | _ => none

/-- The length written by take must still describe the unread suffix. -/
private def take (s : State) (n : Nat) (next : State → Reply) : Reply :=
  match runInput n ops s.h.next (input.size - s.h.next) none with
  | none => next {s with ptr := some none}
  | some (p,pos,left) => do
    guard (pos + left = input.size)
    next {s with h.next := pos, ptr := some (some p)}

mutual
  private def execute (s : State) (next : State → Reply) : Stmt → Reply
    | .absent => next s
    | .block xs => sequence s next xs
    | .branch c y n => branch input width s (execute s next y) (execute s next n) c
    | .declare [⟨"next","const uint8_t *",some (.call "const uint8_t *"
        (.convert .function "const uint8_t *(*)(Input *, size_t)"
          (.fn "take" "const uint8_t *(Input *, size_t)"))
        [.unary "&" "Input *" (.arrow "in" "Input" (.load (.param "h" "Header *"))),
         count]),none,false⟩] => do
      take input ops s (← word input width s count) next
    | .eval x => do next (← assign input width s x)
    | .ret (.convert .truth "_Bool" x) => return ((← word input width s x) != 0,s.value,s.h)
    | _ => none

  private def sequence (s : State) (next : State → Reply) : List Stmt → Reply
    | [] => next s
    | x :: xs => execute s (fun t => sequence t next xs) x
end

private def loop (test : Expr) (body : Stmt) (tail : List Stmt) (s : State) : Nat → Reply
  | 0 => none
  | fuel+1 =>
    branch input width s
      (execute input width ops s (fun t => loop test body tail {t with ptr := none} fuel) body)
      (sequence input width ops s (fun _ => none) tail) test

def run (h : Header) (fuel : Nat) : Program → Reply
  | ⟨"read_field","_Bool","static ",
      [⟨"h","Header *",none,none,false⟩,⟨"width","unsigned int",none,none,false⟩,
       ⟨"value","unsigned int *",none,none,false⟩],.block (.whileLoop test body :: tail)⟩ =>
    loop input width ops test body tail {h} fuel
  | _ => none

end

def imported :=
  (Recovery.imports.find? (fun x => x.program.name == "read_field")).get (by rfl)

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The mask and both shifts are defined even when width is zero. -/
theorem ready (input : ByteArray) (width : Nat) (ops : Ops) (h : Header) (fuel : Nat)
    (bounded : width ≤ 10) (enough : ¬ h.available < width) :
    run input width ops h (fuel+1) imported.program =
      some (true,some (h.bits &&& ((1 <<< width) - 1)),
        ⟨h.next,h.bits >>> width,h.available - width⟩) := by
  change (if h.available < width then _ else _) = _
  rw [if_neg enough]
  have ⟨shift,_,debit,positive,small⟩ := extract_bounds (available := h.available) bounded enough
  change width < 32 at shift
  change width ≤ h.available at debit
  change 1 ≤ 1 <<< width at positive
  change 1 <<< width < 2^32 at small
  simp [sequence,execute,assign,word,shl,sub,checked,shift,debit,positive,small,guard]

/-- A failed take returns immediately. A backed byte advances the cursor
and is inserted above the pending bits before the next loop test. -/
theorem refill (input : ByteArray) (width : Nat) (h : Header) (fuel : Nat)
    (bounded : width ≤ 10) (more : h.available < width) (bits : h.bits < 2^h.available) :
    run input width Native.inputOps h (fuel+1) imported.program =
      match runInput 1 Native.inputOps h.next (input.size - h.next) none with
      | none => some (false,none,h)
      | some (p,pos,_) =>
        run input width Native.inputOps
          ⟨pos,h.bits ||| (byteAt input p <<< h.available),h.available + 8⟩ fuel imported.program := by
  change (if h.available < width then _ else _) = _
  rw [if_pos more]
  cases read : runInput 1 Native.inputOps h.next (input.size - h.next) none with
  | none =>
    simp [-Native.take_cursor,execute,sequence,word,take,checked,read,branch]
  | some triple =>
    obtain ⟨p,pos,left⟩ := triple
    have ⟨present,_,leftOk,shift,count,_⟩ :=
      refill_bounds (input := input) (h := h) bounded more bits read
    change h.available < 32 at shift
    change h.available + 8 ≤ 17 at count
    have fits : h.available + 8 < 2^32 := by omega
    have byte : input[p].toNat < 2^32 := by
      have := input[p].toNat_lt
      omega
    have room : input[p].toNat <<< h.available < 2^32 := by
      rw [Nat.shiftLeft_eq]
      calc
        _ < 2^8 * 2^h.available :=
          Nat.mul_lt_mul_of_pos_right input[p].toNat_lt (Nat.two_pow_pos _)
        _ ≤ 2^32 := by
          rw [← Nat.pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
    simp [-Native.take_cursor,execute,sequence,word,take,checked,read,branch,assign,byteAt,
      getElem?_pos input p present,leftOk,shl,shift,fits,byte,room,guard]
    rfl

end RegScript.Zstd.Header
