import RegScript.CSource.Fault.Control
import RegScript.CSource.Clang.Access

namespace RegScript.CSource.Fault.Control
open RestrictedC.Verifier (Program Expr Stmt Binding)

mutual
  private def constant : Expr → Bool
    | .zero _ | .num .. | .enumVal _ => true
    | .var n _ => ["LL_DEFAULT","OF_DEFAULT","ML_DEFAULT"].contains n
    | .init _ xs | .filling xs => constants xs
    | .convert _ _ e => constant e
    | _ => false
  private def constants : List Expr → Bool
    | [] => true
    | e::es => constant e && constants es
end

/-- The model evaluates initializers before installing the new binding.
No evaluated operand may refer to that binding. Static declarations
supply constant data to the storage model. -/
private def binding (v : Binding) : Bool :=
  match v.init with
  | none => !v.isStatic
  | some e =>
    (!v.isStatic || (v.ty.startsWith "const " && constant e)) &&
      (Clang.Access.expr e {}).any (fun uses => !uses.names.contains v.name)

mutual
  /-- Labels occur only directly under the switch block or stacked on
  another label. No jump into a switch can bypass a local declaration. -/
  private def statement (void stop next label : Bool) : Stmt → Bool
    | .absent | .comment _ | .eval _ => true
    | .ret _ => !void
    | .exit => void
    | .stop => stop
    | .next => next
    | .declare vs => !label && vs.all binding
    | .localEnum .. => !label
    | .block xs => statements void stop next false xs
    | .branch _ y n => statement void stop next false y && statement void stop next false n
    | .forLoop init _ _ body =>
      (match init with
        | .declare vs => vs.all binding
        | .absent => true
        | _ => false) && statement void true true false body
    | .doLoop body _ | .whileLoop _ body => statement void true true false body
    | .switch e (.block xs) => e.ty == "unsigned int" && statements void true next true xs
    | .label (.num _ "int") s | .label (.enumVal _) s | .fallback s =>
      label && statement void stop next true s
    | .switch .. | .label .. | .debug _ => false
  private def statements (void stop next label : Bool) : List Stmt → Bool
    | [] => true
    | x::xs => statement void stop next label x && statements void stop next label xs
end

def supported (p : Program) := statement (p.result == "void") false false false p.body

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- This checks all imported statement shapes, including unselected
arms. It does not assert that any particular execution succeeds. -/
theorem release : ∀ x ∈ Clang.Release.allImports,
    (Clang.readDeclaration x.source).map (fun p => supported p.2) = some true := by
  have checked : Clang.Release.allImports.all (fun x => supported x.program) = true := by
    decide +kernel
  intro x mem
  rw [Clang.Release.declarations x mem]
  exact congrArg some (List.all_eq_true.mp checked x mem)

end RegScript.CSource.Fault.Control
