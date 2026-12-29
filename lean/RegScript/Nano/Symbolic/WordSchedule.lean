import RegScript.Nano.Symbolic.WordValidation
/-! Topologically numbered bit-vector circuit. Keep wide arithmetic as
one operation so signature verification need not materialize a gate per
bit of every intermediate partial product. -/
namespace RegScript.NanoBase.WordSchedule
open Std.Tactic.BVDecide

private structure Key where
  width : Nat
  expr : BVExpr width
  deriving DecidableEq

private instance : Hashable Key := ⟨fun k => hash k.expr⟩
private def key {w} (x : BVExpr w) : Key := ⟨w,x⟩

private structure Graph where
  limit : Option Nat := none
  ids : Std.HashMap Key Nat := {}
  rows : Array Row := #[]

private abbrev Build := StateT Graph (Except String)

private def emit (w : Nat) (op : String) (a : Nat) (b : Nat := 0) (isPred : Bool := false) : Build Nat := do
  let i := (← get).rows.size
  if let some cap := (← get).limit then
    if i ≥ cap then throw "word row limit exceeded"
  modify fun g => {g with rows := g.rows.push ⟨w,op,a,b,isPred⟩}
  return i

private def emitPred (op : String) (a : Nat) (b : Nat := 0) := emit 1 op a b true

private def inputs (k : Key) : List Key :=
  match k.expr with
  | .var _ | .const _ => []
  | .un _ a | .extract _ _ a | .replicate _ a _ => [key a]
  | .bin a _ b | .append a b _ | .shiftLeft a b | .shiftRight a b
  | .arithShiftRight a b => [key a,key b]

private def lower (k : Key) : Build Nat := do
  let ids := (← get).ids
  let ref := fun {w} (x : BVExpr w) => ids[key x]!
  match k.expr with
  | .var i => emit k.width "input" i
  | .const v => emit k.width "const" v.toNat
  | .extract i _ a => emit k.width "extract" (ref a) i
  | .replicate n a _ => emit k.width "repeat" (ref a) n
  | .append a b _ => emit k.width "concat" (ref a) (ref b)
  | .bin a op b =>
    let name := match op with
      | .and => "and" | .or => "or" | .xor => "xor" | .add => "add"
      | .mul => "mul" | .udiv => "udiv" | .umod => "umod"
    emit k.width name (ref a) (ref b)
  | .un .not a => emit k.width "not" (ref a)
  | .un (.arithShiftRightConst n) a => emit k.width "asr" (ref a) n
  | .un (.rotateLeft n) a => emit k.width "rol" (ref a) n
  | .un (.rotateRight n) a => emit k.width "ror" (ref a) n
  | .un .reverse a => emit k.width "reverse" (ref a)
  | .un .clz a => emit k.width "clz" (ref a)
  | .un .cpop a => emit k.width "cpop" (ref a)
  | .shiftLeft a b => emit k.width "shl" (ref a) (ref b)
  | .shiftRight a b => emit k.width "shr" (ref a) (ref b)
  | .arithShiftRight a b => emit k.width "ashr" (ref a) (ref b)

-- A full ladder can have tens of thousands of dependent expressions.
-- Traverse it with an explicit stack and reuse each shared subexpression.
private def word (x : BVExpr w) : Build Nat := do
  let mut todo := [key x]
  repeat
    let k::rest := todo | break
    todo := rest
    if (← get).ids.contains k then continue
    let ids := (← get).ids
    let missing := (inputs k).filter fun child => !ids.contains child
    if missing.isEmpty then
      let id ← lower k
      modify fun g => {g with ids := g.ids.insert k id}
    else todo := missing ++ k::rest
  return (← get).ids[key x]!

private def predicate : BVLogicalExpr → Build Nat
  | .const v => emitPred "const" v.toNat
  | .literal (.bin a op b) => do
    emitPred (match op with | .eq => "eq" | .ult => "ult") (← word a) (← word b)
  | .literal (.getLsbD a i) => do emitPred "extract" (← word a) i
  | .not p => do emitPred "not" (← predicate p)
  | .gate op p q => do
    let name := match op with
      | .and => "and" | .or => "or" | .xor => "xor" | .beq => "eq"
    emitPred name (← predicate p) (← predicate q)
  | .ite c p q => do
    let test ← predicate c
    let yes ← emitPred "and" test (← predicate p)
    let no ← emitPred "and" (← emitPred "not" test) (← predicate q)
    emitPred "or" yes no

private def build (p : BVLogicalExpr) (limit : Option Nat) : Except String (Nat × Array Row) := do
  let (output,g) ← (predicate (Lean.ShareCommon.shareCommon p)).run {limit}
  return (output,g.rows)

def compile (p : BVLogicalExpr) (limit : Option Nat := none) : Except String (Nat × Array Row) :=
  match build p limit with
  | .error e => .error e
  | .ok (i, rows) =>
    if limit.all (rows.size ≤ ·) && validate p i rows then .ok (i, rows) else .error "word schedule validation failed"

theorem compile_correct (p : BVLogicalExpr) (i : Nat) (rows : Array Row)
    {limit : Option Nat} (compiled : compile p limit = .ok (i, rows)) (a : BVExpr.Assignment) :
    (reconstruct i rows).map (BVLogicalExpr.eval a) = some (p.eval a) := by
  unfold compile at compiled
  split at compiled
  · contradiction
  · split at compiled
    · rename_i ok
      cases compiled
      rw [(validate_iff ..).mp (Bool.and_eq_true_iff.mp ok).2, Option.map_some, expand_eq]
    · contradiction

theorem compile_size (p : BVLogicalExpr) (i : Nat) (rows : Array Row) (limit : Nat)
    (compiled : compile p (some limit) = .ok (i, rows)) : rows.size ≤ limit := by
  unfold compile at compiled
  split at compiled
  · contradiction
  · split at compiled
    · rename_i ok
      cases compiled
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    · contradiction

end RegScript.NanoBase.WordSchedule
