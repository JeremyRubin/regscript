import RegScript.Verifier.IR

/-! Evaluation order for the restricted expression language. Strict nodes
consume all operands. Conditional and short-circuit nodes select which
child to evaluate. Only sizeof retains an unevaluated expression. -/
namespace RegScript.CSource.Fault
open RestrictedC.Verifier

inductive Atom where
  | param (name : String) (ty : Ty)
  | var (name : String) (ty : Ty)
  | fn (name : String) (ty : Ty)
  | enumVal (name : String)
  | num (n : Nat) (ty : Ty)
  | hex (n : Nat) (ty : Ty)
  | yes | no | null | signBit | one32
  | maxVal (width : Nat)
  | sizeOfExpr (e : Expr)
  | sizeOfTy (t : Ty)
  | alignment
  | zero (t : Ty)

inductive Op where
  | atom (a : Atom)
  | group
  | read (t : Ty)
  | convert (explicit : Bool) (how : Cast) (t : Ty)
  | unary (op : String) (t : Ty)
  | post (op : String) (t : Ty)
  | binary (op : String) (t lhs : Ty)
  | modify (op : String) (t promoted : Ty)
  | call (t : Ty)
  | index (t : Ty)
  | field (arrow : Bool) (name : String) (t : Ty)
  | literal (t : Ty)
  | init (t : Ty)
  | designator (name : String)
  | filling

inductive Code where
  | strict (op : Op) (args : List Code)
  | short (orElse : Bool) (t : Ty) (x y : Code)
  | choose (t : Ty) (c x y : Code)

private def atom (a : Atom) := Code.strict (.atom a) []

private def pair (op t lhs : String) (x y : Code) : Code :=
  if op = "&&" then .short false t x y
  else if op = "||" then .short true t x y
  else .strict (.binary op t lhs) [x,y]

mutual
  def compile : Expr → Code
    | .param n t => atom (.param n t)
    | .var n t => atom (.var n t)
    | .fn n t => atom (.fn n t)
    | .enumVal n => atom (.enumVal n)
    | .num n t => atom (.num n t)
    | .hex n t => atom (.hex n t)
    | .yes => atom .yes
    | .no => atom .no
    | .null => atom .null
    | .signBit => atom .signBit
    | .one32 => atom .one32
    | .maxVal w => atom (.maxVal w)
    | .sizeOfExpr e => atom (.sizeOfExpr e)
    | .sizeOfTy t => atom (.sizeOfTy t)
    | .alignment => atom .alignment
    | .zero t => atom (.zero t)
    | .group x => .strict .group [compile x]
    | .load x => .strict (.read x.ty) [compile x]
    | .convert k t x => .strict (.convert false k t) [compile x]
    | .cast k t x => .strict (.convert true k t) [compile x]
    | .unary op t x => .strict (.unary op t) [compile x]
    | .post op t x => .strict (.post op t) [compile x]
    | .op op t x y => pair op t x.ty (compile x) (compile y)
    | .update op t p x y => .strict (.modify op t p) [compile x,compile y]
    | .cond t c x y => .choose t (compile c) (compile x) (compile y)
    | .call t f xs => .strict (.call t) (compile f :: arguments xs)
    | .index t x y => .strict (.index t) [compile x,compile y]
    | .dot n t x => .strict (.field false n t) [compile x]
    | .arrow n t x => .strict (.field true n t) [compile x]
    | .literal t x => .strict (.literal t) [compile x]
    | .init t xs => .strict (.init t) (arguments xs)
    | .designator n x => .strict (.designator n) [compile x]
    | .filling xs => .strict .filling (arguments xs)
  def arguments : List Expr → List Code
    | [] => []
    | x::xs => compile x :: arguments xs
end

private def Atom.expr : Atom → Expr
  | .param n t => .param n t
  | .var n t => .var n t
  | .fn n t => .fn n t
  | .enumVal n => .enumVal n
  | .num n t => .num n t
  | .hex n t => .hex n t
  | .yes => .yes
  | .no => .no
  | .null => .null
  | .signBit => .signBit
  | .one32 => .one32
  | .maxVal w => .maxVal w
  | .sizeOfExpr e => .sizeOfExpr e
  | .sizeOfTy t => .sizeOfTy t
  | .alignment => .alignment
  | .zero t => .zero t

private def Op.restore : Op → List Expr → Option Expr
  | .atom a, [] => some a.expr
  | .group, [x] => some (.group x)
  | .read t, [x] => if t = x.ty then some (.load x) else none
  | .convert false k t, [x] => some (.convert k t x)
  | .convert true k t, [x] => some (.cast k t x)
  | .unary op t, [x] => some (.unary op t x)
  | .post op t, [x] => some (.post op t x)
  | .binary op t lhs, [x,y] =>
    if lhs = x.ty ∧ op ≠ "&&" ∧ op ≠ "||" then some (.op op t x y) else none
  | .modify op t p, [x,y] => some (.update op t p x y)
  | .call t, f::xs => some (.call t f xs)
  | .index t, [x,y] => some (.index t x y)
  | .field false n t, [x] => some (.dot n t x)
  | .field true n t, [x] => some (.arrow n t x)
  | .literal t, [x] => some (.literal t x)
  | .init t, xs => some (.init t xs)
  | .designator n, [x] => some (.designator n x)
  | .filling, xs => some (.filling xs)
  | _,_ => none

mutual
  def Code.restore : Code → Option Expr
    | .strict op xs => do op.restore (← restoreArgs xs)
    | .short o t x y => do return .op (if o then "||" else "&&") t (← x.restore) (← y.restore)
    | .choose t c x y => do return .cond t (← c.restore) (← x.restore) (← y.restore)
  def restoreArgs : List Code → Option (List Expr)
    | [] => some []
    | x::xs => do return (← x.restore) :: (← restoreArgs xs)
end

/-- Recover every typed source operand from the instructions alone,
including postfix updates, implicit loads and the callee of each call. -/
theorem lossless (e : Expr) : (compile e).restore = some e := by
  induction e using Expr.rec (motive_2 := fun xs => restoreArgs (arguments xs) = some xs) with
  | op op t x y hx hy =>
    simp only [compile,pair]
    split
    · subst op; rw [Code.restore,hx,hy]; rfl
    · split
      · subst op; rw [Code.restore,hx,hy]; rfl
      · rename_i left right
        simp [Code.restore,restoreArgs,hx,hy,Op.restore,left,right]
  | _ => first | rfl | simp_all [compile,arguments,Code.restore,restoreArgs,Op.restore]

theorem injective {x y : Expr} (h : compile x = compile y) : x = y :=
  Option.some.inj ((lossless x).symm.trans ((congrArg Code.restore h).trans (lossless y)))

end RegScript.CSource.Fault
