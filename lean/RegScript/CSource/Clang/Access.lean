import RegScript.CSource.Clang.Release

/-! Static checks over the complete recovered release inventory. Check
both arms and loop bodies even when the containing function can fail.
A named pointer still needs a dynamic proof about its allocation. -/
namespace RegScript.CSource.Clang.Access
open RestrictedC.Verifier

/-- Follow address formation back through casts and offsets. A literal
(including a null pointer) cannot serve as the base of an access. -/
private def based : Expr → Bool
  | .param .. | .var .. | .call .. | .dot .. | .arrow .. | .index .. | .literal .. => true
  | .unary "&" .. => true
  | .unary "*" _ e | .post _ _ e => based e
  | .group e | .load e | .convert _ _ e | .cast _ _ e | .op "+" _ e _ | .op "-" _ e _ => based e
  | .cond _ _ x y => based x && based y
  | _ => false

private def effect : Expr → Bool
  | .op "=" .. | .update .. | .call .. | .post .. | .unary "++" .. | .unary "--" .. => true
  | _ => false

/-- Direct calls stay within the imported definitions and the small
library boundary. Only the named callback fields are indirect calls. -/
private def checkCall : Expr → Bool
  | .convert .function _ (.fn name _) =>
    ["memset","memcpy","memcmp","memmove","malloc","calloc","free","__builtin_clz"].contains name ||
    Release.allImports.any (fun x => x.program.name == name)
  | .convert .unqual _ (.arrow name _ _) =>
    ["authenticate","finish","sighash","domain","schnorr","digest","chain","fetch","store"].contains name
  | .load (.arrow "visit" _ _) => true
  | _ => false

abbrev Uses := List String

mutual
  def expr : Expr → Uses → Option Uses
    | .var n _, ns => some (n :: ns)
    | .param .., ns | .enumVal .., ns | .fn .., ns | .num .., ns | .hex .., ns
    | .yes, ns | .no, ns | .null, ns | .signBit, ns | .maxVal .., ns | .one32, ns
    | .sizeOfExpr _, ns | .sizeOfTy _, ns | .alignment, ns | .zero _, ns => some ns
    | .group x, ns | .load x, ns | .convert _ _ x, ns | .cast _ _ x, ns | .dot _ _ x, ns
    | .literal _ x, ns | .designator _ x, ns => expr x ns
    | .unary op _ x, ns => do
      guard (["!", "&", "++", "--", "-", "~"].contains op || (op == "*" && based x))
      expr x ns
    | .post op _ x, ns => do
      guard (op == "++" || op == "--")
      expr x ns
    | .arrow _ _ x, ns => do
      guard (based x)
      expr x ns
    | .index _ x y, ns => do
      guard (based x)
      expr x (← expr y ns)
    | .op op _ x y, ns => do
      guard (["!=", "%", "&", "&&", "*", "+", "-", "/", "<", "<<", "<=", "=", "==", ">", ">=", ">>",
        "^", "|", "||"].contains op)
      expr x (← expr y ns)
    | .update op _ _ x y, ns => do
      guard (["&=", "+=", "-=", "<<=", ">>=", "|="].contains op)
      expr x (← expr y ns)
    | .cond _ t x y, ns => do expr t (← expr x (← expr y ns))
    | .call _ f xs, ns => do
      guard (checkCall f)
      expr f (← exprs xs ns)
    | .init _ xs, ns | .filling xs, ns => exprs xs ns
  private def exprs : List Expr → Uses → Option Uses
    | [], ns => some ns
    | x :: xs, ns => do expr x (← exprs xs ns)
end

private def declare (v : Binding) (later : Uses) : Option Uses := do
  let outer := later.filter (· != v.name)
  let some init := v.init | return outer
  guard (later.contains v.name)
  expr init outer

/- Traverse backwards in lexical scope. A use in sizeof cannot discharge
an initializer. A nested declaration hides the outer name. -/
mutual
  def stmt : Stmt → Uses → Option Uses
    | .absent, ns | .exit, ns | .stop, ns | .next, ns | .comment _, ns | .localEnum .., ns => some ns
    | .block xs, ns => do return (← stmts xs []) ++ ns
    | .declare vs, ns => vs.foldrM declare ns
    | .eval x, ns => do
      guard (effect x)
      expr x ns
    | .ret x, ns => expr x ns
    | .branch c y n, ns => do expr c ((← stmt y []) ++ (← stmt n []) ++ ns)
    | .forLoop start c inc body, ns => do
      guard (effect inc)
      return (← stmt start (← expr c (← expr inc (← stmt body [])))) ++ ns
    | .whileLoop c body, ns | .doLoop body c, ns | .switch c body, ns => do
      expr c ((← stmt body []) ++ ns)
    | .label x first, ns => do expr x (← stmt first ns)
    | .fallback first, ns | .debug first, ns => stmt first ns
  private def stmts : List Stmt → Uses → Option Uses
    | [], ns => some ns
    | x :: xs, ns => do stmt x (← stmts xs ns)
end

def checked (p : Program) : Bool :=
  p.params.all (fun v => v.init.isNone) &&
  match stmt p.body [] with
  | none => false
  | some ns => ns.all (fun n =>
    ["LL_DEFAULT","OF_DEFAULT","ML_DEFAULT","ML_BASE","ML_BITS","LL_BASE","LL_BITS"].contains n)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem release : ∀ x ∈ Release.allImports,
    (readDeclaration x.source).map (fun p => checked p.2) = some true := by
  have all : Release.allImports.all (fun x => checked x.program) := by rfl
  intro x mem
  rw [Release.declarations x mem,Option.map_some,List.all_eq_true.mp all x mem]

theorem ignored_initializer (name ty : String) (e : Expr) (ns : Uses)
    (unused : name ∉ ns) :
    stmt (.declare [.initialized name ty e]) ns = none := by
  simp [stmt,List.foldrM,declare,Binding.initialized,unused,guard,failure]

theorem literal_deref (ty : Ty) (n : Nat) (ns : Uses) :
    expr (.load (.unary "*" ty (.cast .bit (ty ++ " *") (.num n)))) ns = none := by
  rfl

theorem null_deref (ty : Ty) (ns : Uses) :
    expr (.load (.unary "*" ty .null)) ns = none := by
  rfl

/-- Even a pointer parameter fails if the load is discarded. The
unevaluated sizeof operand does not count as a later reference. -/
example (p : Expr) :
    stmt (.block [
      .declare [.initialized "ignored" w8 (.load (.unary "*" w8 p))],
      .ret (.sizeOfExpr (.var "ignored" w8))]) [] = none := by rfl

end RegScript.CSource.Clang.Access
