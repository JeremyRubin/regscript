import RegScript.CSource.Fault.Values

/-! Checked expression operations. Read-modify-write evaluates its
destination once. Unsupported cases have no successful step. -/
namespace RegScript.CSource.Fault
open RestrictedC.Verifier (Ty Cast)

structure Objects (σ : Type) where
  abi : ABI
  lookup : σ → Bool → String → Option Address
  temporary : Ty → State σ → Option (Address × State σ)

namespace ABI

def stride (abi : ABI) (t : Ty) : Option Shape := do
  let l ← abi.pointee t
  guard (0 < l.bytes ∧ 0 < l.align)
  return l

/-- Formation permits one past the end. Reading that location requires
a separate positive-width range check. -/
def advance (m : Memory) (p : Ptr) (n : Int) (l : Shape) : Option Address := do
  guard (m.range p 0 l.align)
  let q ← m.offset p (n * l.bytes)
  guard (m.range (some q) 0 l.align)
  return q

private def compareAddress (m : Memory) : Ptr → Option (Option Nat)
  | none => some none
  | some a => do
    guard (m.valid (some a))
    return some (m.base a.ptr.block + a.ptr.offset)

def binary (abi : ABI) (m : Memory) (op t : String) : Value → Value → Option Value
  | .num x, .num y => Value.num <$> Integer.binary op t x y
  | .ptr p, .num n => do
    guard (op == "+" || op == "-")
    return .ptr (some (← advance m p (if op == "+" then n else -n) (← abi.stride t)))
  | .ptr p, .ptr q => do
    if op == "==" || op == "!=" then
      let equal := (← compareAddress m p) == (← compareAddress m q)
      return .bool (equal == (op == "=="))
    let d ← m.difference p q (← abi.stride t).bytes 64
    match op with
    | "-" => return .num d
    | ">=" => return .bool (decide (0 ≤ d))
    | _ => none
  | _,_ => none

def convert (abi : ABI) (m : Memory) (t : Ty) : Cast → Value → Option Value
  | .unqual, .loc _ a => abi.load m a t
  | .integral, .num x => Value.num <$> Integer.cast t x
  | .truth, x => Value.bool <$> x.truth
  -- Clang can convert the null pointer constant (void *)0 again.
  | .nullPtr, .num 0 | .nullPtr, .ptr none => some (.ptr none)
  | .array, .loc ty a => do
    let l ← abi.shape ty
    guard (m.range (some a) l.bytes l.align)
    return .ptr (some a)
  | .bit, .ptr (some a) => do
    let align ← if t == "void *" || t == "const void *" then some 1
      else (abi.stride t).map Shape.align
    guard (m.range (some a) 0 align)
    return .ptr (some a)
  | .bit, .ptr none => some (.ptr none)
  | .function, .fn n => some (.fn n)
  | .noop, x => some x
  | _,_ => none

end ABI

abbrev Call (σ : Type) := Value → List Value → State σ → Option (Value × State σ)

namespace Objects
variable {σ : Type} (o : Objects σ)

def atom (env : σ) : Atom → Option Value
  | .param n t => Value.loc t <$> o.lookup env true n
  | .var n t => Value.loc t <$> o.lookup env false n
  | .fn n _ => some (.fn n)
  | .enumVal n => Value.num <$> o.abi.enum n
  | .num n _ | .hex n _ => some (.num n)
  | .yes | .one32 => some (.num 1)
  | .no => some (.num 0)
  | .null => some (.ptr none)
  | .signBit => some (.num (2^63))
  | .maxVal w => some (.num (2^(if w = 0 then 64 else w) - 1))
  | .sizeOfExpr e => do return .num (← o.abi.shape e.ty).bytes
  | .sizeOfTy t => do return .num (← o.abi.shape t).bytes
  | .alignment => some (.num o.abi.maxAlign)
  | .zero t => do o.abi.decode t (List.replicate (← o.abi.shape t).bytes 0)

def change (s : State σ) (a : Address) (t : Ty) (post : Bool)
    (compute : Value → Option Value) : Option (Value × State σ) := do
  let x ← o.abi.load s.memory a t
  let y ← compute x
  let m ← o.abi.store s.memory a t y
  return (if post then x else y,{s with memory := m})

def increment (m : Memory) (op t : String) : Value → Option Value
  | .num x => Value.num <$> Integer.unary op t x
  | .ptr p => o.abi.binary m (if op == "++" then "+" else "-") t (.ptr p) (.num 1)
  | _ => none

def apply (call : Call σ) (opKind : Op) (xs : List Value) (s : State σ) :
    Option (Value × State σ) := do
  let m := s.memory
  match opKind, xs with
  | .atom a, [] => return (← o.atom s.env a,s)
  | .group, [x] => return (x,s)
  | .read t, [.loc _ a] => return (← o.abi.load m a t,s)
  | .convert _ k t, [x] => return (← o.abi.convert m t k x,s)
  | .index t, [.ptr p,.num n] =>
    return (.loc t (← ABI.advance m p n (← o.abi.shape t)),s)
  | .field true name t, [.ptr (some a)] | .field false name t, [.loc _ a] =>
    return (.loc t (← o.abi.field m a name t),s)
  | .field false name t, [.record parent bytes] =>
    let off ← o.abi.fieldOffset parent name
    let l ← o.abi.shape t
    guard (off + l.bytes ≤ bytes.length)
    return (← o.abi.decode t ((bytes.drop off).take l.bytes),s)
  | .unary "&" _, [.loc _ a] =>
    guard (m.valid (some a))
    return (.ptr (some a),s)
  | .unary "*" t, [.ptr (some a)] =>
    let l ← o.abi.shape t
    guard (m.range (some a) l.bytes l.align)
    return (.loc t a,s)
  | .unary "!" _, [x] => return (.bool (!(← x.truth)),s)
  | .unary op t, [.num x] => return (.num (← Integer.unary op t x),s)
  | .unary op t, [.loc _ a] | .post op t, [.loc _ a] =>
    guard (op == "++" || op == "--")
    o.change s a t (match opKind with | .post .. => true | _ => false) (o.increment m op t)
  | .binary "=" _ _, [.loc t a,v] =>
    return (v,{s with memory := ← o.abi.store m a t v})
  | .binary op _ lhs, [x,y] => return (← o.abi.binary m op lhs x y,s)
  | .modify op t promoted, [.loc _ a,.num y] =>
    o.change s a t false fun
      | .num x => Value.num <$> Integer.update op t promoted x y
      | .ptr p => do o.abi.binary m (← Integer.compound op) t (.ptr p) (.num y)
      | _ => none
  | .literal t, [v] =>
    let (a,r) ← o.temporary t s
    return (.loc t a,{r with memory := ← o.abi.store r.memory a t v})
  | .init _, ys | .filling, ys => return (.items ys,s)
  | .designator n, [x] => return (.designated n x,s)
  | .call _, f :: args => call f args s
  | _,_ => none

def steps (call : Call σ) : Steps (State σ) Value :=
  ⟨o.apply call,Value.truth,Value.bool⟩

theorem read_checked (call : Call σ) (s r : State σ) (ty t : Ty) (a : Address) (v : Value)
    (ok : o.apply call (.read t) [.loc ty a] s = some (v,r) ∨
      ∃ explicit, o.apply call (.convert explicit .unqual t) [.loc ty a] s = some (v,r)) :
    r = s ∧ o.abi.load s.memory a t = some v := by
  have read : (o.abi.load s.memory a t).bind (fun x => some (x,s)) = some (v,r) := by
    rcases ok with h | ⟨_,h⟩ <;> exact h
  obtain ⟨x,h,eq⟩ := Option.bind_eq_some_iff.mp read
  cases eq
  exact ⟨rfl,h⟩

theorem change_checked {s r : State σ} {t : Ty} {a : Address} {v : Value}
    {post : Bool} {compute : Value → Option Value}
    (ok : o.change s a t post compute = some (v,r)) :
    ∃ x y, o.abi.load s.memory a t = some x ∧ compute x = some y ∧
      o.abi.store s.memory a t y = some r.memory ∧ v = (if post then x else y) := by
  simp only [change,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨x,read,y,step,m,write,eq⟩ := ok
  cases eq
  exact ⟨x,y,read,step,write,rfl⟩

end Objects
end RegScript.CSource.Fault
