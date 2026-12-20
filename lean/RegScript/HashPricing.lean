import RegScript.ChargePrograms

/-! One expression language for all seven hash pricing helpers. A named
input has the same C type in every signature. Local bindings are size_t.
The execution here uses naturals within the public input limits. -/
namespace RegScript.RestrictedC.Pricing

inductive Arg where
  | len | length | parts | pre | width | size | rounds | preimage | depth | leaf | logical
  | setup | revisits
  deriving DecidableEq, BEq

def Arg.name : Arg → String
  | .len => "len"
  | .length => "length"
  | .parts => "parts"
  | .pre => "prefix"
  | .width => "width"
  | .size => "size"
  | .rounds => "rounds"
  | .preimage => "preimage"
  | .depth => "depth"
  | .leaf => "leaf"
  | .logical => "logical_blocks"
  | .setup => "setup"
  | .revisits => "revisits"

def Arg.isUnsigned : Arg → Bool
  | .width | .size | .rounds | .depth | .leaf => true
  | _ => false

inductive Op where | add | sub | mul | div | rem

inductive Expr where
  | var (name : Arg)
  | lit (n : Nat)
  | bin (op : Op) (l r : Expr)
  | choose (test : Arg) (yes no : Expr)
  | units (n : Expr) (width : Nat)
  | blocks (len : Expr)

structure Program where
  name : String
  args : List Arg
  bind : Option (Arg × Expr)
  result : Expr

structure Padding where
  extra : Nat
  block : Nat

def padding : Padding := ⟨9, 64⟩

def Padding.run (p : Padding) (units : Nat → Nat → Nat) (len : Nat) :=
  units (len + p.extra) p.block

/-- Calls are resolved by the caller. The verifier can supply the
bodies recovered from the translation unit, including nested calls. -/
structure Helpers where
  units : Nat → Nat → Nat
  blocks : Nat → Nat

def generated : Helpers := ⟨unitsProgram.eval,padding.run unitsProgram.eval⟩

def Expr.eval (calls : Helpers) (env : Arg → Nat) : Expr → Nat
  | .var name => env name
  | .lit n => n
  | .choose x a b => if env x = 0 then b.eval calls env else a.eval calls env
  | .units n width => calls.units (n.eval calls env) width
  | .blocks n => calls.blocks (n.eval calls env)
  | .bin op l r =>
    let x := l.eval calls env
    let y := r.eval calls env
    match op with
    | .add => x + y
    | .sub => x - y
    | .mul => x * y
    | .div => x / y
    | .rem => x % y

def Program.run (p : Program) (calls : Helpers) (env : Arg → Nat) :=
  let locals := match p.bind with
    | none => env
    | some (a, e) => fun v => if v == a then e.eval calls env else env v
  p.result.eval calls locals

open Expr
private def setup := bin .add (lit 1) (units (bin .add (var .parts) (lit 2)) 8)
private def chainArgs : List Arg := [.pre, .parts, .width, .size, .rounds]
private def parent (n : Expr) := bin .add (bin .add n (var .width)) (var .size)
private def pathSetup := bin .add (lit 1) (units (bin .add (lit 2) (var .depth)) 8)

def blocksProgram : Program :=
  ⟨"blocks", [.len], none, units (bin .add (var .len) (lit padding.extra)) padding.block⟩

def vector : Program := ⟨"vector_work", [.length, .parts], none,
  bin .add (blocks (var .length)) (units (var .parts) 8)⟩

def chain : Program := ⟨"chain_work", chainArgs, some (.setup, setup),
  choose .rounds (bin .add (bin .add (var .setup) (bin .div (var .pre) (lit 64)))
    (bin .mul (var .rounds) (blocks (parent (bin .rem (var .pre) (lit 64))))))
    (var .setup)⟩

def declaredChain : Program := ⟨"declared_chain_work", chainArgs,
  some (.revisits, choose .rounds (bin .sub (var .rounds) (lit 1)) (lit 0)),
  bin .add (bin .add setup (bin .mul (var .rounds) (blocks (parent (var .pre)))))
    (units (bin .mul (var .revisits) (var .parts)) 8)⟩

def pathBlocks : Program := ⟨"path_blocks", [.preimage, .size, .depth, .leaf], none,
  bin .add (bin .mul (var .depth) (blocks (var .preimage)))
    (bin .mul (var .leaf) (blocks (bin .sub (var .preimage) (var .size))))⟩

def path : Program := ⟨"path_work", [.logical, .depth, .leaf], none,
  bin .add (bin .add (bin .add pathSetup (var .logical)) (var .depth)) (var .leaf)⟩

def declaredPath : Program := ⟨"declared_path_work", [.preimage, .depth, .leaf], none,
  bin .add pathSetup (bin .mul (bin .add (var .depth) (var .leaf))
    (bin .add (blocks (var .preimage)) (lit 1)))⟩

private def Op.text : Op → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .rem => "%"

private def Expr.render (prec : Nat) : Expr → String
  | .lit n => toString n
  | .var v => v.name
  | .units x w => s!"units({x.render 0}, {w})"
  | .blocks x => s!"blocks({x.render 0})"
  | .choose test a b =>
    let text := s!"{test.name} ? {a.render 0} : {b.render 0}"
    if prec > 0 then "(" ++ text ++ ")" else text
  | .bin op a b =>
    let level := match op with | .add | .sub => 1 | _ => 2
    let text := a.render level ++ " " ++ op.text ++ " " ++ b.render (level+1)
    if prec > level then "(" ++ text ++ ")" else text

def Program.render (p : Program) : String :=
  let params := p.args.map fun a => (if a.isUnsigned then "unsigned " else "size_t ") ++ a.name
  let localVar := p.bind.toList.map fun (a,e) => s!"    size_t {a.name} = {e.render 0};"
  let body := match p.result with
    | .bin .add a b =>
      if (p.result.render 0).length > 88 then
        ["    return " ++ a.render 1, "           + " ++ b.render 2 ++ ";"]
      else ["    return " ++ p.result.render 0 ++ ";"]
    | _ => ["    return " ++ p.result.render 0 ++ ";"]
  String.intercalate "\n" (["static size_t " ++ p.name ++ "(" ++ String.intercalate ", " params ++ ")",
    "{"] ++ localVar ++ body ++ ["}"])

def regions := [blocksProgram, vector, chain, declaredChain, pathBlocks, path, declaredPath].map
  fun p => (p.name, p.render)

end RegScript.RestrictedC.Pricing
