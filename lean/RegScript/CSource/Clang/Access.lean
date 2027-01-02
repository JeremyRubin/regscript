import RegScript.CSource.Clang.Release

/-! Static checks over the complete recovered release inventory. Check
both arms and loop bodies even when the containing function can fail.
A named pointer still needs a dynamic proof about its allocation. -/
namespace RegScript.CSource.Clang.Access
open RestrictedC.Verifier

/-- Follow address formation through casts and offsets. Reject direct
numeric and null bases. A C compound literal names an object. -/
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

/-- Check direct callee names against the imports and library functions.
Indirect calls must use one of the named callback fields. -/
private def checkCall : Expr → Bool
  -- The walker calls two handlers checked separately in Extensions.Source.
  | .convert .function _ (.fn "rs_extension" "Outcome (Machine *, Reader *, uint8_t, unsigned int, _Bool)")
  | .convert .function _ (.fn "rs_initial_state" "Outcome (Machine *, unsigned int, uint64_t, _Bool)") => true
  | .convert .function _ (.fn name _) =>
    ["memset","memcpy","memcmp","memmove","malloc","calloc","free","__builtin_clz","rs_page_instruction"].contains name ||
    Release.allImports.any (fun x => x.program.name == name)
  | .convert .unqual "void (*)(RsWorkspace *)"
      (.arrow "release_reads" "void (*const)(RsWorkspace *)" _) => true
  | .convert .unqual _ (.arrow name _ _) =>
    ["authenticate","finish","sighash","domain","schnorr","digest","chain","fetch","store"].contains name
  | .load (.arrow "visit" _ _) => true
  | _ => false

/-- Keep operator sites separate from local names. Leaving a lexical
scope cannot hide a comparison that occurred inside it. -/
structure Uses where
  names : List String := []
  sites : List Expr := []

instance : Append Uses where
  append x y := ⟨x.names ++ y.names,x.sites ++ y.sites⟩

/-- Recognize integers positively. A function pointer typedef such as
Z16Page and an array spelling cannot pass as integers. -/
private def numeric (t : Ty) : Bool :=
  [i,u,sz,b,w8,w16,w32,w64,"long","unsigned long","unsigned long long",
   "int16_t","int64_t","Outcome","RsWorkspaceError"].contains t

private def pointer (t : Ty) : Bool := t == "Z16Page" || (tagChars t).contains '*'

private def conversion (kind : Cast) (t : Ty) (x : Expr) : Bool :=
  match kind with
  | .integral | .truth => numeric x.ty && numeric t
  | .bit => pointer x.ty && pointer t
  | .array => (tagChars x.ty).contains '[' && pointer t
  | .function | .nullPtr => pointer t
  | .unqual | .noop =>
    -- On the unsigned-long ABI these typedefs name the same type.
    ((kind matches .noop) && x.ty == w64 && t == sz) ||
    (pointer x.ty && pointer t) || x.ty == "const " ++ t || (x.ty == "const bool" && t == b)

/-- Short-circuit operators test truth, and assignment copies a value.
An offset preserves the pointer type and has an integer right operand.
Keep every other non-numeric pair for the exact inventory below. -/
private def ordinary (op t : String) (x y : Expr) : Bool :=
  op == "&&" || op == "||" || (op == "=" && x.ty == y.ty) ||
  (numeric y.ty && (numeric x.ty ||
    ((op == "+" || op == "-") && pointer x.ty && t == x.ty)))

mutual
  def expr : Expr → Uses → Option Uses
    | .var n _, ns => some {ns with names := n :: ns.names}
    | .param .., ns | .enumVal .., ns | .fn .., ns | .num .., ns | .hex .., ns
    | .yes, ns | .no, ns | .null, ns | .signBit, ns | .maxVal .., ns | .one32, ns
    | .sizeOfExpr _, ns | .sizeOfTy _, ns | .alignment, ns | .zero _, ns => some ns
    | .group x, ns | .load x, ns | .dot _ _ x, ns
    | .literal _ x, ns | .designator _ x, ns => expr x ns
    | .convert k t x, ns | .cast k t x, ns => do
      guard (conversion k t x)
      expr x ns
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
      guard (based x && numeric y.ty)
      expr x (← expr y ns)
    | e@(.op op t x y), ns => do
      guard (["!=", "%", "&", "&&", "*", "+", "-", "/", "<", "<<", "<=", "=", "==", ">", ">=", ">>",
        "^", "|", "||"].contains op)
      let ns := if ordinary op t x y then ns else {ns with sites := e :: ns.sites}
      expr x (← expr y ns)
    | .update op t _ x y, ns => do
      guard (["&=", "+=", "-=", "<<=", ">>=", "|="].contains op)
      guard (numeric y.ty && (numeric x.ty || (op == "+=" && pointer x.ty && t == x.ty)))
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
  let outer := {later with names := later.names.filter (· != v.name)}
  let some init := v.init | return outer
  guard (later.names.contains v.name)
  expr init outer

/- Traverse backwards in lexical scope. A use in sizeof cannot discharge
an initializer. A nested declaration hides the outer name. -/
mutual
  def stmt : Stmt → Uses → Option Uses
    | .absent, ns | .exit, ns | .stop, ns | .next, ns | .comment _, ns | .localEnum .., ns => some ns
    | .block xs, ns => do return (← stmts xs {}) ++ ns
    | .declare vs, ns => vs.foldrM declare ns
    | .eval x, ns => do
      guard (effect x)
      expr x ns
    | .ret x, ns => expr x ns
    | .branch c y n, ns => do expr c ((← stmt y {}) ++ (← stmt n {}) ++ ns)
    | .forLoop start c inc body, ns => do
      guard (effect inc)
      return (← stmt start (← expr c (← expr inc (← stmt body {})))) ++ ns
    | .whileLoop c body, ns | .doLoop body c, ns | .switch c body, ns => do
      expr c ((← stmt body {}) ++ ns)
    | .label x first, ns => do expr x (← stmt first ns)
    | .fallback first, ns | .debug first, ns => stmt first ns
  private def stmts : List Stmt → Uses → Option Uses
    | [], ns => some ns
    | x :: xs, ns => do stmt x (← stmts xs ns)
end

def sites (p : Program) : Option (List (String × Expr)) := do
  guard (p.params.all (fun v => v.init.isNone))
  let ns ← stmt p.body {}
  guard (ns.names.all (fun n =>
    ["LL_DEFAULT","OF_DEFAULT","ML_DEFAULT","ML_BASE","ML_BITS","LL_BASE","LL_BITS"].contains n ||
      (p.name == "rs_packed_alu" && ["alu_groups","alu_kinds"].contains n)))
  return ns.sites.map (p.name,·)

def checked (p : Program) : Bool := (sites p).isSome

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- The first four sites use program addresses. Their interpretation
as offsets requires a common backing object. The decoder compares a
literal pointer with null. Keep the types and both full operands. -/
def comparisons : List (String × Expr) :=
  let data := "const uint8_t *"
  let idx := Expr.load (.var "i" u)
  let body (j : Expr) := Expr.load (.dot "data" data (.dot "body" "RsSpan"
    (.index "DequeRoutine" (.convert .array "DequeRoutine *" (.var "defs" "DequeRoutine[255]")) j)))
  [("rs_program_position",.op "-" "long"
      (ProgramReader.readerAt (.load (.param "r" "Reader *")) (.load (.param "offset" sz)))
      (.load (.arrow "program_start" data (.load (.param "m" "Machine *"))))),
   ("rs_batch_visit",.op ">=" i
      (.convert .unqual data (.dot "data" "const uint8_t *const"
        (.arrow "body" "const RsSpan" (.load (.var "def" "const DequeRoutine *")))))
      (ProgramReader.readerAt (.load (.var "r" "Reader *")) (.convert .integral sz (.num 0)))),
   ("run_deque_program",.op "==" i (body idx) (body (.op "-" u idx (.convert .integral u (.num 1))))),
   ("rs_scan_decoded",.op "==" i (body idx) (body (.op "-" u idx (.convert .integral u (.num 1))))),
   ("read_literals",.op "!=" i (.load (.arrow "plain" data (.load (.param "lit" "Literals *"))))
      (.convert .bit data .null))]

/-- Exact inventory of pointer comparisons and differences outside the
unevaluated operands of sizeof. A failed parse or rejected conversion
fails the inventory. Runtime provenance requires a separate proof. -/
theorem pointer_sites :
    ((Release.allImports.map fun x => (readDeclaration x.source).bind fun p => sites p.2).mapM id).map
      List.flatten = some comparisons := by
  have parsed : (Release.allImports.map fun x => (readDeclaration x.source).bind fun p => sites p.2) =
      Release.allImports.map fun x => sites x.program := by
    apply List.map_congr_left
    intro x mem
    rw [Release.declarations x mem]
    rfl
  rw [parsed]
  rfl

theorem release : ∀ x ∈ Release.allImports,
    (readDeclaration x.source).map (fun p => checked p.2) = some true := by
  have present {α : Type} {xs : List (Option α)} {ys : List α} (ok : xs.mapM id = some ys) :
      ∀ x ∈ xs, x.isSome = true := by
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih =>
      simp only [List.mapM_cons,id_eq,bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,first,_,rest,_⟩ := ok
      exact List.forall_mem_cons.mpr ⟨by rw [first]; rfl,ih rest⟩
  obtain ⟨_,found,_⟩ := Option.map_eq_some_iff.mp pointer_sites
  intro x mem
  have ok := present found _ (List.mem_map_of_mem mem)
  rw [Release.declarations x mem] at ok ⊢
  exact congrArg some ok

/-- Both spellings of the size cast in rs_policy_op must still
visit the local supplying the length. -/
example (abi : WordABI) (ns : Uses) :
    expr (Canonical.expr abi (.cast .integral sz (.load (.var "n" w64)))) ns =
      some {ns with names := "n" :: ns.names} := by cases abi <;> rfl

example (ns : Uses) :
    expr (.cast .noop sz (.param "visit" "Z16Page")) ns = none := by rfl

example (ns : Uses) :
    expr (.cast .integral w64 (.param "visit" "Z16Page")) ns = none := by rfl

theorem ignored_initializer (name ty : String) (e : Expr) (ns : Uses)
    (unused : name ∉ ns.names) :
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
      .ret (.sizeOfExpr (.var "ignored" w8))]) {} = none := by rfl

end RegScript.CSource.Clang.Access
