import Std

/-! Restricted bodies of the resident C verifier. Distinguish an addressable
location from its loaded value. Operators retain their result type after
operand conversions. -/
namespace RegScript.RestrictedC.Verifier

abbrev Ty := String
def u := "unsigned int"
def i := "int"
def b := "_Bool"
def sz := "size_t"
def w8 := "uint8_t"
def w16 := "uint16_t"
def w32 := "uint32_t"
def w64 := "uint64_t"

inductive Cast where
  | integral | truth | bit | noop | nullPtr | array | function | unqual

inductive Expr where
  | param (name : String) (ty : Ty)
  | var (name : String) (ty : Ty)
  | enumVal (name : String)
  | fn (name : String) (ty : Ty)
  | num (n : Nat) (ty : Ty := "int")
  | hex (n : Nat) (ty : Ty := "int")
  | yes | no | null | signBit
  | maxVal (width : Nat)
  | one32
  | group (x : Expr)
  | load (x : Expr)
  | convert (how : Cast) (ty : Ty) (x : Expr)
  | cast (how : Cast) (ty : Ty) (x : Expr)
  | unary (op : String) (ty : Ty) (x : Expr)
  | post (op : String) (ty : Ty) (x : Expr)
  | op (symbol : String) (ty : Ty) (l r : Expr)
  | update (symbol : String) (ty promoted : Ty) (l r : Expr)
  | cond (ty : Ty) (test yes no : Expr)
  | call (ty : Ty) (callee : Expr) (args : List Expr)
  | index (ty : Ty) (base offset : Expr)
  | dot (field : String) (ty : Ty) (base : Expr)
  | arrow (field : String) (ty : Ty) (base : Expr)
  | sizeOfExpr (x : Expr)
  | sizeOfTy (ty : Ty)
  | alignment
  | literal (ty : Ty) (init : Expr)
  | init (ty : Ty) (items : List Expr)
  | designator (name : String) (x : Expr)
  | zero (ty : Ty)
  | filling (items : List Expr)

def Expr.ty : Expr → Ty
  | .param _ t | .var _ t | .fn _ t | .num _ t | .hex _ t | .convert _ t _
  | .cast _ t _ | .unary _ t _ | .post _ t _ | .op _ t _ _ | .update _ t _ _ _
  | .cond t .. | .call t .. | .index t .. | .dot _ t _ | .arrow _ t _
  | .literal t _ | .init t _ | .zero t => t
  | .group x | .load x | .designator _ x => x.ty
  | .enumVal _ | .yes | .no => i
  | .null => "void *"
  | .signBit => "unsigned long long"
  | .one32 => u
  | .maxVal n => if n < 32 && n != 0 then i else if n == 32 then u else if n == 0 then "unsigned long" else "unsigned long long"
  | .sizeOfExpr _ | .sizeOfTy _ | .alignment => "unsigned long"
  | .filling _ => ""

structure Binding where
  name : String
  ty : Ty
  init : Option Expr := none
  bound : Option String := none
  isStatic : Bool := false

def Binding.named (name : String) (ty : Ty) : Binding := {name, ty}

def Binding.initialized (name : String) (ty : Ty) (x : Expr) : Binding := {name, ty, init := some x}

inductive Stmt where
  | absent
  | block (stmts : List Stmt)
  | declare (vars : List Binding)
  | eval (e : Expr)
  | ret (e : Expr)
  | exit
  | branch (test : Expr) (yes : Stmt) (no : Stmt)
  | forLoop (start : Stmt) (test inc : Expr) (body : Stmt)
  | whileLoop (test : Expr) (body : Stmt)
  | doLoop (body : Stmt) (test : Expr)
  | switch (key : Expr) (body : Stmt)
  | label (value : Expr) (first : Stmt)
  | fallback (first : Stmt)
  | stop | next
  | debug (stmt : Stmt)
  | comment (text : String)
  | localEnum (first : String) (rest : List String)

structure Program where
  name : String
  result : Ty
  storage : String
  params : List Binding
  body : Stmt

end RegScript.RestrictedC.Verifier
