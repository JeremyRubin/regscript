import RegScript.Verifier.IR

/-! C11 printer. Only explicit conversions appear in the source. Clang
recovers the implicit ones and the tree proofs check them independently. -/
namespace RegScript.RestrictedC.Verifier

private def spelling (t : Ty) :=
  (t.replace "_Bool" "bool").replace "unsigned int" "unsigned"

private def joinType (ty name : String) :=
  spelling ty ++ (if ty.endsWith "*" then "" else " ") ++ name

private def suffix (t : Ty) := if t == u then "u" else ""

private def comma (xs : List String) :=
  String.intercalate ", " (xs.filter (!·.isEmpty))

def Expr.render : Expr → String
  | .param n _ | .var n _ | .fn n _ | .enumVal n => n
  | .num n t => toString n ++ suffix t
  | .hex n t => "0x" ++ (String.ofList (Nat.toDigits 16 n)).toLower ++ suffix t
  | .yes => "true"
  | .no => "false"
  | .null => "NULL"
  | .signBit => "SIGN_BIT"
  | .maxVal n => if n == 0 then "SIZE_MAX" else s!"UINT{n}_MAX"
  | .one32 => "UINT32_C(1)"
  | .group .one32 => "UINT32_C(1)"
  | .group x => "(" ++ x.render ++ ")"
  | .load x | .convert _ _ x => x.render
  | .cast _ t x | .literal t x => "(" ++ spelling t ++ ")" ++ x.render
  | .unary sym _ x => sym ++ x.render
  | .post sym _ x => x.render ++ sym
  | .op sym _ x y | .update sym _ _ x y => x.render ++ " " ++ sym ++ " " ++ y.render
  | .cond _ c x y => c.render ++ " ? " ++ x.render ++ " : " ++ y.render
  | .call _ f args => f.render ++ "(" ++ comma (args.map fun x => x.render) ++ ")"
  | .index _ x y => x.render ++ "[" ++ y.render ++ "]"
  | .dot f _ x => x.render ++ "." ++ f
  | .arrow f _ x => x.render ++ "->" ++ f
  | .sizeOfExpr (.group x) => "sizeof(" ++ x.render ++ ")"
  | .sizeOfExpr x => "sizeof(" ++ x.render ++ ")"
  | .sizeOfTy t => "sizeof(" ++ spelling t ++ ")"
  | .alignment => "_Alignof(max_align_t)"
  | .init _ xs =>
    let text := comma (xs.map fun x => x.render)
    if text == "{0}" then "{0}" else "{" ++ text ++ "}"
  | .designator n x => n ++ " = " ++ x.render
  | .zero _ => ""
  | .filling xs => comma (xs.map fun x => x.render)

private def Binding.render (v : Binding) (first : Bool) : String :=
  let storage := if v.isStatic then "static " else ""
  let (ty, name) := match v.bound with
    | none => (v.ty, v.name)
    | some n =>
      let elem := if v.ty.endsWith " *" then (v.ty.dropEnd 2).toString
                  else (v.ty.splitOn "[").headD v.ty
      (elem, v.name ++ "[" ++ n ++ "]")
  let decl := if first then joinType ty name
              else (if ty.endsWith "*" then "*" else "") ++ name
  storage ++ decl ++ ((v.init.map fun e => " = " ++ e.render).getD "")

private def indent (n : Nat) := "\n" ++ String.ofList (List.replicate n ' ')

private def lineStart (s : Stmt) (n : Nat) :=
  match s with
  | .debug _ => "\n"
  | .label .. | .fallback _ => indent (n - 4)
  | _ => indent n

private def sep (s : Stmt) (n : Nat) :=
  match s with
  | .block _ => " "
  | _ => indent n

def Stmt.render (n : Nat) : Stmt → String
  | .absent => ""
  | .declare vars =>
    comma (vars.zipIdx.map fun (v,k) => v.render (k == 0)) ++ ";"
  | .block xs =>
    "{" ++ String.join (xs.map fun x => lineStart x (n+4) ++ x.render (n+4)) ++ indent n ++ "}"
  | .eval e => e.render ++ ";"
  | .exit => "return;"
  | .ret e => "return " ++ e.render ++ ";"
  | .branch c x .absent => "if (" ++ c.render ++ ") " ++ x.render n
  | .branch c x y => "if (" ++ c.render ++ ") " ++ x.render n ++ sep x n ++ "else " ++ y.render n
  | .forLoop .absent test inc body =>
    "for (; " ++ test.render ++ "; " ++ inc.render ++ ") " ++ body.render n
  | .forLoop start test inc body =>
    "for (" ++ start.render n ++ " " ++ test.render ++ "; " ++ inc.render ++ ") " ++ body.render n
  | .whileLoop test body => "while (" ++ test.render ++ ") " ++ body.render n
  | .doLoop body test => "do " ++ body.render n ++ " while (" ++ test.render ++ ");"
  | .switch key body => "switch (" ++ key.render ++ ") " ++ body.render n
  | .label v first => "case " ++ v.render ++ ":" ++ lineStart first n ++ first.render n
  | .fallback first => "default:" ++ lineStart first n ++ first.render n
  | .next => "continue;"
  | .stop => "break;"
  | .debug s => "#ifdef RS_STEP_DEBUG" ++ indent n ++ s.render n ++ "\n#endif"
  | .comment t => "/* " ++ t ++ " */"
  | .localEnum first rest => "enum { " ++ comma (first :: rest) ++ " };"

-- Only break after separators. A continued expression stays indented
-- past the first statement of the controlled block.
private def wrapLine (line : String) : String := Id.run do
  if line.length ≤ 104 then return line
  let start := line.trimAsciiStart.toString
  let n := line.length - start.length
  let comment := start.startsWith "/*"
  let mut out := ""
  let mut cur := ""
  for word in line.splitOn " " do
    if cur.length > 66 && cur.length + word.length > 92 &&
        (comment || cur.endsWith ", " || cur.endsWith "&& " || cur.endsWith "|| ") then
      out := out ++ cur.trimAsciiEnd.toString
      cur := if comment then indent n ++ " * " else indent (n + 8)
    cur := cur ++ word ++ " "
  return out ++ cur.trimAsciiEnd.toString

def Program.render (p : Program) :=
  let head := p.storage ++ joinType p.result p.name
  let params := comma (p.params.map (·.render true))
  let text := head ++ "(" ++ params ++ ")\n" ++ p.body.render 0
  String.intercalate "\n" ((text.splitOn "\n").map wrapLine)

def regions (programs : List Program) := programs.map fun p => (p.name, p.render)

end RegScript.RestrictedC.Verifier
