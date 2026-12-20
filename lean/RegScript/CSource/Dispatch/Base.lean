import RegScript.CSourceFrontend
import RegScript.Verifier.Source.Value
import RegScript.Verifier.Source.Hash

/-! Base and hash dispatch use the same typed switch programs as the C
printer. Resolve only enum numbers with Clang. Rebuild the complete bodies
independently to check the calls, argument order, shared labels and default. -/
namespace RegScript.CSource
open RestrictedC.Verifier

private abbrev Arms (α : Type) := List (List (String × Nat) × α)

private def peel : Stmt → List String × Stmt
  | .label (.enumVal name) nested =>
    let (names, action) := peel nested
    (name :: names, action)
  | action => ([], action)

private def readArms (unit : String) (program : Program) (identify : Stmt → Option α) :
    Lean.Elab.Term.TermElabM (Arms α) := do
  let .block statements := program.body | throwError "expected a switch body"
  let some (.switch _ (.block arms)) := statements.getLast?
    | throwError "expected a final switch in {program.name}"
  let file ← Lean.getFileName
  let mut table := []
  for arm in arms do
    let (names, action) := peel arm
    if names.isEmpty then continue
    let some target := identify action | throwError "unsupported arm in {program.name}: {names}"
    let labels ← names.mapM fun name => do return (name, ← clangEnum name file unit)
    table := (labels, target) :: table
  return table.reverse

private def selectArm (arms : Arms α) (op : Nat) : Option α :=
  (arms.find? fun (labels, _) => labels.any (fun (_, n) => op == n)).map Prod.snd

private def machine := Expr.load (.param "m" "Machine *")
private def reader := Expr.load (.param "r" "Reader *")
private def opcode := Expr.load (.param "op" u)
private def destination := Expr.load (.param "dst" u)

private def invoke (name : String) (args : List Expr) : Expr :=
  let signature := String.intercalate ", " (args.map Expr.ty)
  .call b (.convert .function ("_Bool (*)(" ++ signature ++ ")")
    (.fn name ("_Bool (" ++ signature ++ ")"))) args

private def body (cases : Arms α) (action : α → Expr) : Stmt :=
  let arms := cases.map fun (labels, target) =>
    labels.foldr (fun tag nested => .label (.enumVal tag.1) nested) (Stmt.ret (action target))
  .switch opcode (.block (arms ++ [.fallback (.ret (.convert .truth b .no))]))

namespace BaseExec

inductive Helper where
  | hash (family : Nat)
  | slice | joinBits | join | digits | sumAbs | verifyEqual | sighash
  deriving DecidableEq

private inductive Arm where
  | read | hash | slice | joinBits | join | digits | sumAbs | verifyEqual | sighash
  deriving Lean.ToExpr

private def identify : Stmt → Option Arm
  | .ret (.convert .truth _ (.op "&&" ..)) => some .read
  | .ret (.call _ (.convert .function _ (.fn name _)) _) =>
    match name with
    | "rs_hash_op" => some .hash
    | "slice" => some .slice
    | "join_bits" => some .joinBits
    | "join" => some .join
    | "digits" => some .digits
    | "sum_abs" => some .sumAbs
    | "verify_equal" => some .verifyEqual
    | "sighash" => some .sighash
    | _ => none
  | _ => none

local elab "baseArms!" : term => do
  return Lean.toExpr (← readArms "values.c" Value.rsBaseOp identify)

private def arms : Arms Arm := baseArms!

private def readCode : Expr :=
  let n := Expr.var "n" w8
  let data := Expr.var "data" "RsSpan"
  let stream := Expr.unary "&" "Reader *" (.arrow "stream" "Reader" machine)
  let byte := invoke "rs_byte" [reader,.unary "&" "uint8_t *" n]
  let take := invoke "rs_take" [stream,.convert .integral sz (.load n),.unary "&" "RsSpan *" data]
  let write := invoke "rs_write_value" [machine,destination,.load data]
  .convert .truth b ([Expr.load n,take,write].foldl
    (fun acc x => .op "&&" i acc (.convert .integral i x)) (.convert .integral i byte))

private def Arm.code : Arm → Expr
  | .read => readCode
  | .hash => invoke "rs_hash_op" [machine,reader,opcode,destination]
  | .slice => invoke "slice" [machine,reader,destination]
  | .joinBits => invoke "join_bits" [machine,reader,destination]
  | .join => invoke "join" [machine,reader,destination]
  | .digits => invoke "digits" [machine,reader,destination]
  | .sumAbs => invoke "sum_abs" [machine,reader,destination]
  | .verifyEqual => invoke "verify_equal" [machine,reader,destination]
  | .sighash => invoke "sighash" [machine,reader,destination]

set_option maxRecDepth 8192 in
theorem switch_projection : Value.rsBaseOp.body = .block [
    .declare [.named "data" "RsSpan"], .declare [.named "n" w8], body arms Arm.code] := rfl

inductive Target where
  | read | helper (h : Helper) | reject
  deriving DecidableEq

def route (family : Nat) : Target :=
  match selectArm arms family with
  | none => .reject
  | some .read => .read
  | some .hash => .helper (.hash family)
  | some .slice => .helper .slice
  | some .joinBits => .helper .joinBits
  | some .join => .helper .join
  | some .digits => .helper .digits
  | some .sumAbs => .helper .sumAbs
  | some .verifyEqual => .helper .verifyEqual
  | some .sighash => .helper .sighash

def wire (family : Fin 16) : Target :=
    match family.val with
    | 0 => .read
    | 1 | 7 | 14 => .helper (.hash family.val)
    | 3 => .helper .slice
    | 4 => .helper .joinBits
    | 6 => .helper .join
    | 9 => .helper .digits
    | 10 => .helper .sumAbs
    | 12 => .helper .verifyEqual
    | 13 => .helper .sighash
    | _ => .reject

theorem route_eq (family : Fin 16) : route family.val = wire family := by
  revert family
  decide +kernel

end BaseExec

namespace HashExec

inductive Handler where | vector | path | chain
  deriving DecidableEq, Lean.ToExpr

private def identify : Stmt → Option Handler
  | .ret (.call _ (.convert .function _ (.fn name _)) _) =>
    match name with
    | "hash_vector" => some .vector
    | "path" => some .path
    | "chain" => some .chain
    | _ => none
  | _ => none

local elab "hashArms!" : term => do
  return Lean.toExpr (← readArms "hash.c" Hash.rsHashOp identify)

private def arms : Arms Handler := hashArms!

private def Handler.code (h : Handler) : Expr :=
  let name := match h with
    | .vector => "hash_vector" | .path => "path" | .chain => "chain"
  invoke name [machine,reader,destination]

set_option maxRecDepth 8192 in
theorem switch_projection : Hash.rsHashOp.body = .block [body arms Handler.code] := rfl

def route (op : Nat) := selectArm arms op

def wire (op : Fin 16) : Option Handler := match op.val with
    | 1 => some .vector | 7 => some .path | 14 => some .chain | _ => none

theorem route_eq (op : Fin 16) : route op = wire op := by
  revert op
  decide +kernel

end HashExec
end RegScript.CSource
