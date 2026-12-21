import RegScript.ZstdSource

/-! The seven static arrays in z16.c are fully initialized by signed
int literals, each converted to the declared element type. Reject any
other expression or conversion instead of evaluating arbitrary C. -/
namespace RegScript.Zstd.Tables
open Lean (Json)

private def field (j : Json) (key : String) := j.getObjValAs? String key

private def one (j : Json) : Except String Json := do
  let #[x] ← (← j.getObjVal? "inner").getArr? | throw "unsupported table expression"
  return x

private def typeOf (j : Json) := CSource.clangType (j.getObjValD "type")

private def literal (j : Json) : Except String Int := do
  unless (← typeOf j) == "int" do throw "unsupported table literal type"
  let negative := (← field j "kind") == "UnaryOperator"
  let n ← if negative then do
      unless (← field j "opcode") == "-" && !(← j.getObjValAs? Bool "isPostfix") do
        throw "unsupported unary operator in table"
      one j
    else pure j
  unless (← field n "kind") == "IntegerLiteral" && (← typeOf n) == "int" &&
      n.getObjValD "inner" == .null do throw "unsupported table literal"
  let some k := (← field n "value").toNat? | throw "unsupported integer literal"
  return if negative then -(k : Int) else k

private def element (ty : String) (j : Json) : Except String Int := do
  unless (← field j "kind") == "ImplicitCastExpr" && (← field j "castKind") == "IntegralCast" &&
      (← typeOf j) == ty do throw "unsupported table conversion"
  let k ← literal (← one j)
  let fits := match ty with
    | "int16_t" => -32768 ≤ k && k ≤ 32767
    | "uint8_t" => 0 ≤ k && k ≤ 255
    | "uint32_t" => 0 ≤ k && k ≤ 4294967295
    | _ => false
  unless fits do throw s!"unsupported table value {k} for {ty}"
  return k

private def read (ds : Array Json) (ty name : String) : Except String (List Int) := do
  let #[d] := ds.filter (fun j => j.getObjValD "name" == .str name)
    | throw s!"expected one declaration of {name}"
  let init ← one d
  let .arr xs := init.getObjValD "inner" | throw s!"unsupported initializer for {name}"
  let array := s!"const {ty}[{xs.size}]"
  unless (← field d "kind") == "VarDecl" && (← field d "storageClass") == "static" &&
      (← field d "init") == "c" && d.getObjValD "tls" == .null && (← typeOf d) == array &&
      (← field init "kind") == "InitListExpr" && (← typeOf init) == array &&
      init.getObjValD "array_filler" == .null do throw s!"unsupported initializer for {name}"
  xs.toList.mapM (element ty)

elab "seqArray!" kind:str name:str : term => do
  let ds ← CSource.clangDeclarations name.getString (← Lean.getFileName) decoderUnit decoderFlags
  match read ds kind.getString name.getString with
  | .error msg => throwError "{msg}"
  | .ok xs =>
    if kind.getString == "int16_t" then return Lean.toExpr xs
    return Lean.toExpr (xs.map Int.toNat)

end RegScript.Zstd.Tables
