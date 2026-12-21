import RegScript.Zstd.Header.Read

/-! Execute the forward FSE header up to the call to build_fse. A
failed read can leave the log initialized. Only success publishes
the input cursor and supplies the frequency prefix to the builder. -/
namespace RegScript.Zstd.Header.Fse
open RestrictedC (builtinLog2)
open RestrictedC.Verifier (Expr Stmt Program)
open Prefix (checked)

/-- The two optional outputs track the log store and the build request.
The outer option tracks defined execution. -/
abbrev Reply := Option (Option Nat × Option (List Int × ByteArray))

def reject (log : Option Nat) : Reply := some (log,none)

/-- Only the prefix before count can be passed to build_fse. The rest
of the 53-element local array is zero from the initializer. -/
structure State where
  h : Header
  remaining : Nat
  freq : Array Int
  nonzero : Nat

structure Scope where
  maxLog : Option Nat := none
  alphabet : Option Nat := none
  low : Option Nat := none
  log : Option Nat := none
  remaining : Option Nat := none
  count : Option Nat := none
  nonzero : Option Nat := none
  width : Option Nat := none
  threshold : Option Nat := none
  value : Option Nat := none
  extra : Option Nat := none
  skip : Option Nat := none

def shift (a n : Nat) : Option Nat := do
  guard (n < 32)
  checked 32 (a <<< n)

def sub (a b : Nat) : Option Nat := do
  guard (b ≤ a)
  return a - b

def word (s : Scope) : Expr → Option Nat
  | .num n "int" => checked 31 n
  | .num n "unsigned int" => checked 32 n
  | .convert .integral "unsigned int" x => do checked 32 (← word s x)
  | .load (.param "max_log" "unsigned int") => s.maxLog
  | .load (.param "alphabet" "unsigned int") => s.alphabet
  | .load (.unary "*" "unsigned int" (.load (.param "log" "unsigned int *"))) => s.log
  | .load (.var "low" "unsigned int") => s.low
  | .load (.var "remaining" "unsigned int") => s.remaining
  | .load (.var "count" "unsigned int") => s.count
  | .load (.var "nonzero" "unsigned int") => s.nonzero
  | .load (.var "width" "unsigned int") => s.width
  | .load (.var "threshold" "unsigned int") => s.threshold
  | .load (.var "value" "unsigned int") => s.value
  | .load (.var "extra" "unsigned int") => s.extra
  | .load (.var "skip" "unsigned int") => s.skip
  | .op "+" "unsigned int" x y => do checked 32 ((← word s x) + (← word s y))
  | .op "-" "unsigned int" x y => do sub (← word s x) (← word s y)
  | .op "<<" "unsigned int" x y => do shift (← word s x) (← word s y)
  | .cond "unsigned int" c x y => do
    if (← word s c) = 0 then word s y else word s x
  | .call "unsigned int" (.convert .function "unsigned int (*)(uint32_t)"
      (.fn "floor_log2" "unsigned int (uint32_t)")) [x] => do
    builtinLog2.eval (← word s x)
  | _ => none

def branch (s : Scope) (yes no : Reply) : Expr → Reply
  | .op ">" "int" x y => do if (← word s x) > (← word s y) then yes else no
  | .op ">=" "int" x y => do if (← word s x) ≥ (← word s y) then yes else no
  | .op "<" "int" x y => do if (← word s x) < (← word s y) then yes else no
  | .op "==" "int" x y => do if (← word s x) = (← word s y) then yes else no
  | .op "!=" "int" x y => do if (← word s x) ≠ (← word s y) then yes else no
  | x => do if (← word s x) = 0 then no else yes

def failure (log : Option Nat) : Stmt → Reply
  | .ret (.convert .truth "_Bool" (.num 0 "int")) => reject log
  | _ => none

def fieldWidth (s : Scope) (dest : String) : Expr → Option Nat
  | .unary "!" "int" (.call "_Bool"
      (.convert .function "_Bool (*)(Header *, unsigned int, unsigned int *)"
        (.fn "read_field" "_Bool (Header *, unsigned int, unsigned int *)"))
      [.unary "&" "Header *" (.var "h" "Header"),width,
       .unary "&" "unsigned int *" (.var name "unsigned int")]) => do
    guard (name = dest)
    word s width
  | _ => none

def read (input : ByteArray) (h : Header) (width : Nat) (bad : Reply)
    (next : Header → Nat → Reply) : Reply := do
  let (ok,value,t) ← Header.invoke input width h
  if ok then next t (← value) else bad

theorem read_eq (input : ByteArray) (pos width : Nat) (bad : Reply)
    (next : Header → Nat → Reply) (valid : pos ≤ input.size*8) (bounded : width ≤ 10) :
    read input (headerAt input pos) width bad next =
      if pos + width ≤ input.size*8 then
        next (headerAt input (pos + width)) (bitRead input pos width)
      else bad := by
  rw [read,Header.read_field input pos width valid bounded]
  split <;> rfl

abbrev Continue := Nat → State → List Stmt → Reply

private def init (next : Continue) (h : Header) (s : Scope) : List Stmt → Reply
  | .eval (.op "=" "unsigned int"
      (.unary "*" "unsigned int" (.load (.param "log" "unsigned int *"))) size) ::
    .declare [⟨"remaining","unsigned int",some n,none,false⟩] ::
    .declare [⟨"freq","int16_t[53]",some (.init "int16_t[53]" [
      .filling [.zero "int16_t",.convert .integral "int16_t" (.num 0 "int")]]),none,false⟩] ::
    .declare [⟨"count","unsigned int",some count,none,false⟩,
              ⟨"nonzero","unsigned int",some nonzero,none,false⟩] :: rest => do
    let log ← word s size
    let remaining ← word {s with log := some log} n
    guard ((← word s count) = 0)
    next log ⟨h,remaining,#[],← word s nonzero⟩ rest
  | _ => none

def enter (input : ByteArray) (maxLog : Nat) (next : Continue) : Program → Reply
  | ⟨"read_fse","_Bool","static ",
      [⟨"in","Input *",none,none,false⟩,⟨"table","Z16Entry *",none,none,false⟩,
       ⟨"log","unsigned int *",none,none,false⟩,⟨"max_log","unsigned int",none,none,false⟩,
       ⟨"alphabet","unsigned int",none,none,false⟩],
      .block (.declare [⟨"h","Header",some (.init "Header" [
        .load (.unary "*" "Input" (.load (.param "in" "Input *"))),bits,available]),none,false⟩] ::
        .declare [⟨"low","unsigned int",none,none,false⟩] ::
        .branch (.op "||" "int" failed large) no .absent :: rest)⟩ => do
    let h : Header := ⟨0,← word {} bits,← word {} available⟩
    let bad := failure none no
    read input h (← fieldWidth {} "low" failed) bad fun t low =>
      let s : Scope := {maxLog := some maxLog,low := some low}
      branch s bad (init next t s rest) large
  | _ => none

def imported :=
  (Recovery.imports.find? (fun x => x.program.name == "read_fse")).get (by rfl)

def rest : List Stmt :=
  match imported.program.body with
  | .block xs => xs.drop 7
  | _ => []

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private theorem initial (input : ByteArray) (maxLog : Nat) (next : Continue) :
    enter input maxLog next imported.program =
      read input (headerAt input 0) 4 (reject none) fun h low =>
        (checked 32 (low+5)).bind fun size =>
          if size > maxLog then reject none else
            (checked 32 (low+5)).bind fun log =>
              (shift 1 log).bind fun remaining =>
                next log ⟨h,remaining,#[],0⟩ rest := by
  rfl

/-- The first read is short-circuited on truncation. No rejected
log is published. The initialized count loop starts exactly four
bits into the input and owns a zero-filled local array. -/
theorem enter_eq (input : ByteArray) (maxLog : Nat) (next : Continue) :
    enter input maxLog next imported.program =
      if 4 ≤ input.size * 8 then
        let log := bitRead input 0 4 + 5
        if log > maxLog then reject none else
          next log ⟨headerAt input 4,2^log,#[],0⟩ rest
      else reject none := by
  rw [initial,read_eq input 0 4 _ _ (by omega) (by decide)]
  have low := bitRead_bound input 0 4
  have fits : bitRead input 0 4 + 5 < 32 := by omega
  have wordFits : bitRead input 0 4 + 5 < 2^32 := by omega
  have room := Nat.pow_lt_pow_right (by decide : 1 < 2) fits
  simp [shift,checked,guard,fits,wordFits,Nat.one_shiftLeft,room]

theorem parsed :
    CSource.Clang.readDeclaration
      (RestrictedC.readProgram.tree RestrictedC.buildProgram.capacity) =
      some (false,imported.program) := by
  have mem : imported ∈ Recovery.imports := List.get_find?_mem _
  exact Recovery.read_imports _ (List.mem_append_left _ mem)

open Lean in
run_cmd do
  for name in [``parsed,``enter_eq,``read_eq] do
    for ax in ← collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in FSE prelude proof {name}"

end RegScript.Zstd.Header.Fse
