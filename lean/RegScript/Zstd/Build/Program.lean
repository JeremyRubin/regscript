import RegScript.Zstd.Prefix.Run

namespace RegScript.Zstd.BuildFse
open RestrictedC.Verifier (Expr Stmt Program)
open Prefix (checked)

def imported :=
  (Recovery.imports.find? (fun x => x.program.name == "build_fse")).get (by rfl)

set_option maxRecDepth 8192 in
theorem parsed : CSource.Clang.readDeclaration RestrictedC.buildProgram.tree =
    some (false,imported.program) := by
  have member : imported ∈ Recovery.imports := List.get_find?_mem _
  exact Recovery.read_imports _ (List.mem_append_left _ member)

/-- Each outer symbol loop traverses exactly the supplied frequency
prefix. Preserve the bodies and the advance expression for execution. -/
structure Code where
  size : Expr
  start : Nat
  init : Stmt
  step : Expr
  advance : Expr
  finish : Stmt

private def symbols : Stmt → Option Stmt
  | .forLoop (.declare [⟨"s","unsigned int",some (.convert .integral "unsigned int"
      (.num 0 "int")),none,false⟩])
      (.op "<" "int" (.load (.var "s" "unsigned int")) (.load (.param "count" "unsigned int")))
      (.unary "++" "unsigned int" (.var "s" "unsigned int")) body => some body
  | _ => none

def frequency : Expr → Bool
  | .convert .unqual "int16_t" (.index "const int16_t"
      (.load (.param "freq" "const int16_t *")) (.load (.var "s" "unsigned int"))) => true
  | _ => false

def storeSymbol : Stmt → Option Expr
  | .eval (.op "=" "uint8_t" (.dot "symbol" "uint8_t" (.index "Z16Entry"
      (.load (.param "table" "Z16Entry *")) index))
      (.cast .integral "uint8_t" (.load (.var "s" "unsigned int")))) => some index
  | _ => none

private def spread : Stmt → Option Expr
  | .block [.forLoop (.declare [⟨"i","int",some (.num 0 "int"),none,false⟩])
      (.op "<" "int" (.load (.var "i" "int")) (.convert .integral "int" f))
      (.unary "++" "int" (.var "i" "int")) (.block [store,
      .doLoop (.block [.eval (.op "=" "unsigned int" (.var "pos" "unsigned int") advance)])
        (.op ">=" "int" (.load (.var "pos" "unsigned int")) (.load (.var "high" "unsigned int")))])] => do
    guard (frequency f)
    let .load (.var "pos" "unsigned int") ← storeSymbol store | none
    return advance
  | _ => none

def read (p : Program) : Option Code := do
  let [⟨"table","Z16Entry *",none,none,false⟩,⟨"log","unsigned int",none,none,false⟩,
       ⟨"freq","const int16_t *",none,none,false⟩,⟨"count","unsigned int",none,none,false⟩] :=
    p.params | none
  let .block [.declare [⟨"size","const unsigned int",some size,none,false⟩],
      .declare [⟨"high","unsigned int",some (.convert .unqual "unsigned int"
        (.var "size" "const unsigned int")),none,false⟩,
        ⟨"pos","unsigned int",some (.convert .integral "unsigned int" (.num start "int")),none,false⟩],
      .declare [⟨"next","uint16_t[53]",none,none,false⟩],init,
      .declare [⟨"step","const unsigned int",some step,none,false⟩],place,finish] := p.body | none
  guard (start < 2^31)
  return ⟨size,start,← symbols init,step,← spread (← symbols place),finish⟩

set_option maxRecDepth 8192 in
def code := (read imported.program).get (by rfl)

/-- A failed width check indicates an unsupported arithmetic operation.
Every call below proves its operands fit before using the result. -/
def shl (n bits : Nat) : Option Nat := do
  guard (bits < 32)
  checked 32 (n <<< bits)

def tableSize (log : Nat) : Expr → Option Nat
  | .op "<<" "unsigned int" (.num n "unsigned int") (.load (.param "log" "unsigned int")) =>
    shl n log
  | _ => none

theorem tableSize_eq {log : Nat} (hi : log ≤ 9) :
    tableSize log code.size = some (2^log) := by
  have room : 2^log ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  change shl 1 log = _
  simp [shl,guard,checked,Nat.shiftLeft_eq,show log < 32 by omega,
    show 2^log < 2^32 by omega]

def rare (freq : List Int) (s := 0) :=
  ((freq.zipIdx s).filterMap fun (f,i) => if f = -1 then some i else none).reverse

def positive (freq : List Int) (s := 0) :=
  (freq.zipIdx s).flatMap fun (f,i) => List.replicate f.toNat i

def Fits (freq : List Int) (size : Nat) := ∀ f ∈ freq, -1 ≤ f ∧ f ≤ (size : Int)

end RegScript.Zstd.BuildFse
