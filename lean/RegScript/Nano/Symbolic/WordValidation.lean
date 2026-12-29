import Lean.Util.ShareCommon
import Std.Tactic.BVDecide

/-! Translation validation for the word exporter. Interpret each row as
a symbolic expression over earlier rows. The checker consumes no witness. -/
namespace RegScript.NanoBase.WordSchedule
open Std.Tactic.BVDecide

structure Row where
  width : Nat
  op : String
  a : Nat
  b : Nat
  predicate : Bool

def Row.json (r : Row) : String := s!"[{r.width},\"{r.op}\",{r.a},{r.b}]"

structure Word where
  width : Nat
  expr : BVExpr width

inductive Node where
  | word (w : Word)
  | pred (p : BVLogicalExpr)

def getWord (nodes : Array Node) (i : Nat) : Option Word := do
  let .word w ← nodes[i]? | none
  return w

def getPred (nodes : Array Node) (i : Nat) : Option BVLogicalExpr := do
  let .pred p ← nodes[i]? | none
  return p

def Word.atWidth (v : Word) (w : Nat) : Option (BVExpr w) :=
  if h : v.width = w then some (h ▸ v.expr) else none

def wordRow (ns : Array Node) (r : Row) : Option (BVExpr r.width) := do
  let w := r.width
  if r.op == "input" then return .var r.a
  if r.op == "const" then return .const (BitVec.ofNat w r.a)
  let x ← getWord ns r.a
  match r.op with
  | "extract" => return .extract r.b w x.expr
  | "repeat" =>
    if h : w = x.width * r.b then return .replicate r.b x.expr h
    else none
  | "not" => return .un .not (← x.atWidth w)
  | "rol" => return .un (.rotateLeft r.b) (← x.atWidth w)
  | "ror" => return .un (.rotateRight r.b) (← x.atWidth w)
  | "reverse" => return .un .reverse (← x.atWidth w)
  | "clz" => return .un .clz (← x.atWidth w)
  | "cpop" => return .un .cpop (← x.atWidth w)
  | "asr" => return .un (.arithShiftRightConst r.b) (← x.atWidth w)
  | "concat" =>
    let y ← getWord ns r.b
    if h : w = x.width + y.width then return .append x.expr y.expr h
    else none
  | _ =>
    let a ← x.atWidth w
    let y ← getWord ns r.b
    match r.op with
    | "shl" => return .shiftLeft a y.expr
    | "shr" => return .shiftRight a y.expr
    | "ashr" => return .arithShiftRight a y.expr
    | _ =>
      let op ← match r.op with
        | "and" => some BVBinOp.and | "or" => some .or | "xor" => some .xor
        | "add" => some .add | "mul" => some .mul
        | "udiv" => some .udiv | "umod" => some .umod
        | _ => none
      return .bin a op (← y.atWidth w)

def predRow (ns : Array Node) (r : Row) : Option BVLogicalExpr := do
  guard (r.width = 1)
  match r.op with
  | "const" =>
    guard (r.a ≤ 1)
    return .const (r.a == 1)
  | "extract" => return .literal (.getLsbD (← getWord ns r.a).expr r.b)
  | "not" => return .not (← getPred ns r.a)
  | _ =>
    match ← ns[r.a]? with
    | .word a =>
      let b ← (← getWord ns r.b).atWidth a.width
      match r.op with
      | "eq" => return .literal (.bin a.expr .eq b)
      | "ult" => return .literal (.bin a.expr .ult b)
      | _ => none
    | .pred a =>
      let b ← getPred ns r.b
      match r.op with
      | "eq" => return .gate .beq a b
      | "and" => return .gate .and a b
      | "or" => return .gate .or a b
      | "xor" => return .gate .xor a b
      | _ => none

def decodeRow (ns : Array Node) (r : Row) : Option Node := do
  if r.predicate then return .pred (← predRow ns r)
  return .word ⟨r.width, ← wordRow ns r⟩

def step (ns : Array Node) (r : Row) : Option (Array Node) := do
  return ns.push (← decodeRow ns r)

def reconstruct (output : Nat) (rows : Array Row) : Option BVLogicalExpr := do
  getPred (← rows.foldlM step #[]) output

-- The exporter implements a Boolean conditional with four gates.
def expand : BVLogicalExpr → BVLogicalExpr
  | .gate g p q => .gate g (expand p) (expand q)
  | .not p => .not (expand p)
  | .ite c p q => .gate .or (.gate .and (expand c) (expand p))
      (.gate .and (.not (expand c)) (expand q))
  | p => p

theorem expand_eq (p : BVLogicalExpr) (a : BVExpr.Assignment) :
    (expand p).eval a = p.eval a := by
  induction p with
  | ite c p q hc hp hq =>
    simp only [expand, BVLogicalExpr.eval_gate, BVLogicalExpr.eval_not,
      BVLogicalExpr.eval_ite, hc, hp, hq, Gate.eval]
    cases BVLogicalExpr.eval a c <;> simp
  | _ => simp_all [expand]

deriving instance DecidableEq for Gate
deriving instance DecidableEq for BVBinPred
deriving instance DecidableEq for BVPred
deriving instance DecidableEq for BoolExpr

def validate (p : BVLogicalExpr) (output : Nat) (rows : Array Row) : Bool :=
  match reconstruct output rows with
  | none => false
  | some q =>
    let pair := Lean.ShareCommon.shareCommon (q,expand p)
    decide (pair.1 = pair.2)

theorem validate_iff (p : BVLogicalExpr) (output : Nat) (rows : Array Row) :
    validate p output rows = true ↔ reconstruct output rows = some (expand p) := by
  unfold validate
  cases reconstruct output rows with
  | none => simp
  | some q =>
    change decide (q = expand p) = true ↔ some q = some (expand p)
    simp

end RegScript.NanoBase.WordSchedule
