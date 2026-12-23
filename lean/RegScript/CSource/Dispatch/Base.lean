import RegScript.CSource.Dispatch.Switch
import RegScript.Verifier.Source.Value
import RegScript.Verifier.Source.Hash

namespace RegScript.CSource
open RestrictedC.Verifier Dispatch

private def machine := Expr.load (.param "m" "Machine *")
private def reader := Expr.load (.param "r" "Reader *")
private def opcode := Expr.load (.param "op" u)
private def destination := Expr.load (.param "dst" u)

private def invoke (name : String) (args : List Expr) : Expr :=
  let signature := String.intercalate ", " (args.map Expr.ty)
  .call b (.convert .function ("_Bool (*)(" ++ signature ++ ")")
    (.fn name ("_Bool (" ++ signature ++ ")"))) args

namespace BaseExec

inductive Helper where
  | hash (family : Nat)
  | slice | joinBits | join | digits | sumAbs | verifyEqual | sighash
  deriving DecidableEq

private inductive Arm where
  | read | hash | slice | joinBits | join | digits | sumAbs | verifyEqual | sighash
  deriving Lean.ToExpr

private def readCode : Expr :=
  let n := Expr.var "n" w8
  let data := Expr.var "data" "RsSpan"
  let stream := Expr.unary "&" "Reader *" (.arrow "stream" "Reader" machine)
  let byte := invoke "rs_byte" [reader,.unary "&" "uint8_t *" n]
  let take := invoke "rs_take" [stream,.convert .integral sz (.load n),.unary "&" "RsSpan *" data]
  let write := invoke "rs_write_value" [machine,destination,.load data]
  .convert .truth b ([Expr.load n,take,write].foldl
    (fun acc x => .op "&&" i acc (.convert .integral i x)) (.convert .integral i byte))

private def byLayout (packed flat : Expr) : Expr :=
  .convert .truth b (.cond i (.load (.arrow "deques" "Deques *" machine))
    (.convert .integral i packed) (.convert .integral i flat))

private def Arm.code : Arm → Expr
  | .read => readCode
  | .hash => invoke "rs_hash_op" [machine,reader,opcode,destination]
  | .slice => byLayout
      (invoke "rs_packed_slice" [machine,reader,.convert .integral u (.enumVal "RS_SLICE_SHORT"),destination])
      (invoke "slice" [machine,reader,destination])
  | .joinBits => invoke "join_bits" [machine,reader,destination]
  | .join => invoke "join" [machine,reader,destination]
  | .digits => invoke "digits" [machine,reader,destination]
  | .sumAbs => byLayout (invoke "reduce_bytes" [machine,reader,destination])
      (invoke "sum_abs" [machine,reader,destination])
  | .verifyEqual => invoke "verify_equal" [machine,reader,destination]
  | .sighash => invoke "sighash" [machine,reader,destination]

local elab "baseArms!" : term => do
  return Lean.toExpr (← readArms "values.c" "rs_base_op"
    [.read, .hash, .slice, .joinBits, .join, .digits, .sumAbs, .verifyEqual, .sighash]
    (fun a => [.ret (Arm.code a)]))

private def arms : Arms Arm := baseArms!

private def body (table : Arms Arm) : Stmt := .block [
    .declare [.named "data" "RsSpan"], .declare [.named "n" w8],
    switchBody opcode table (fun a => [.ret a.code])]

set_option maxRecDepth 8192 in
theorem switch_projection : Recovered Value.rsBaseOp "rs_base_op" "op" (body arms) := by
  refine ⟨rfl, ?_⟩
  rw [lookup_eq]
  rfl

private def table : Table Value.rsBaseOp "rs_base_op" "op" body := ⟨arms, switch_projection⟩

inductive Target where
  | read | helper (h : Helper) | reject
  deriving DecidableEq

def route (family : Nat) : Target :=
  match table.select family with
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

private def Handler.code (h : Handler) : Expr :=
  let name := match h with
    | .vector => "hash_vector" | .path => "path" | .chain => "chain"
  invoke name [machine,reader,destination]

local elab "hashArms!" : term => do
  return Lean.toExpr (← readArms "hash.c" "rs_hash_op"
    [.vector, .path, .chain] (fun h => [.ret (Handler.code h)]))

private def arms : Arms Handler := hashArms!

private def body (table : Arms Handler) : Stmt :=
  .block [switchBody opcode table (fun h => [.ret h.code])]

set_option maxRecDepth 8192 in
theorem switch_projection : Recovered Hash.rsHashOp "rs_hash_op" "op" (body arms) := by
  refine ⟨rfl, ?_⟩
  rw [lookup_eq]
  rfl

private def table : Table Hash.rsHashOp "rs_hash_op" "op" body := ⟨arms, switch_projection⟩

def route (op : Nat) := table.select op

def wire (op : Fin 16) : Option Handler := match op.val with
    | 1 => some .vector | 7 => some .path | 14 => some .chain | _ => none

theorem route_eq (op : Fin 16) : route op = wire op := by
  revert op
  decide +kernel

end HashExec
end RegScript.CSource
