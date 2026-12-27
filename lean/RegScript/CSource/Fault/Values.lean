import RegScript.CSource.Fault.Evaluate
import RegScript.CSource.Fault.Memory
import RegScript.CSource.Fault.Integer

/-! Checked operations on evaluated values. A location is distinct from
its contents. The ABI supplies object layouts and representations. Its
codec only sees bytes that have already passed a memory check. -/
namespace RegScript.CSource.Fault
open RestrictedC.Verifier (Ty Binding)

inductive Value where
  | num (n : Int)
  | ptr (p : Ptr)
  | loc (t : Ty) (a : Address)
  | fn (name : String)
  | callback (id : Nat)
  | record (t : Ty) (bytes : Bytes)
  | items (xs : List Value)
  | designated (name : String) (x : Value)
  | void

def Value.truth : Value → Option Bool
  | .num n => some (n != 0)
  | .ptr p => some p.isSome
  | .fn _ | .callback _ => some true
  | _ => none

def Value.bool (b : Bool) := Value.num b.toInt

structure Shape where
  bytes : Nat
  align : Nat

structure State (σ : Type) where
  memory : Memory
  env : σ

/-- The target layout determines object sizes, member offsets, pointer
strides and typed encodings. Array identity distinguishes subobjects
that happen to occupy the same bytes. -/
structure ABI where
  layout : Ty → Option Shape
  pointee : Ty → Option Shape
  /-- A live enclosing object supplies its layout, field offset and array id. -/
  member : Address → String → Ty → Option (Shape × Nat × Nat)
  fieldOffset : Ty → String → Option Nat
  decode : Ty → Bytes → Option Value
  encode : Ty → Value → Option Bytes
  enum : String → Option Int
  maxAlign : Nat

namespace ABI
variable (abi : ABI)

/-- Never allow a zero-width layout to turn an actual load into a no-op. -/
def shape (t : Ty) : Option Shape := do
  let l ← abi.layout t
  guard (0 < l.bytes ∧ 0 < l.align)
  return l

def load (m : Memory) (a : Address) (t : Ty) : Option Value := do
  let l ← abi.shape t
  let bs ← m.load (some a) l.bytes l.align
  let v ← abi.decode t bs
  if let .ptr (some p) := v then guard (m.valid (some p))
  return v

def store (m : Memory) (a : Address) (t : Ty) (v : Value) : Option Memory := do
  let l ← abi.shape t
  let bs ← abi.encode t v
  guard (bs.length = l.bytes)
  m.store (some a) bs l.align

theorem load_checked {m : Memory} {a : Address} {t : Ty} {v : Value}
    (ok : abi.load m a t = some v) :
    ∃ l, abi.layout t = some l ∧ 0 < l.bytes ∧ m.readable (some a) l.bytes l.align := by
  simp only [load,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨l,got,bs,read,_⟩ := ok
  simp only [shape,bind,Option.bind_eq_some_iff] at got
  obtain ⟨l',found,_,bound,eq⟩ := got
  cases eq
  have pos : 0 < l.bytes := by simp [guard] at bound; exact bound.1
  exact ⟨l,found,pos,((m.load_iff ..).mp (by rw [read]; rfl)).resolve_left (by omega)⟩

theorem store_checked {m next : Memory} {a : Address} {t : Ty} {v : Value}
    (ok : abi.store m a t v = some next) :
    ∃ l, abi.layout t = some l ∧ 0 < l.bytes ∧ m.canWrite (some a) l.bytes l.align := by
  simp only [store,shape,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨l,⟨l',found,_,bound,eq⟩,bs,_,_,len,write⟩ := ok
  cases eq
  have pos : 0 < l.bytes := by simp [guard] at bound; exact bound.1
  have size : bs.length = l.bytes := by simpa [guard] using len
  have safe := (m.store_iff (some a) bs l.align).mp (by rw [write]; rfl)
  rw [size] at safe
  exact ⟨l,found,pos,safe.resolve_left (by intro h; simp [h] at size; omega)⟩

/-- Restrict a field pointer to the field even if the surrounding
allocation is larger. Check the enclosing object before projecting. -/
def field (m : Memory) (a : Address) (name : String) (t : Ty) : Option Address := do
  let (parent,off,id) ← abi.member a name t
  let l ← abi.shape t
  guard (m.range (some a) parent.bytes parent.align)
  guard (off + l.bytes ≤ parent.bytes)
  let q ← m.offset (some a) off
  guard (m.range (some q) l.bytes l.align)
  return {q with first := q.ptr.offset, limit := q.ptr.offset + l.bytes, arrayId := id}

theorem field_bounds {m : Memory} {a q : Address} {name t : String}
    (ok : abi.field m a name t = some q) :
    q.ptr.block = a.ptr.block ∧ q.first = q.ptr.offset ∧ q.limit ≤ a.limit := by
  simp only [field,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨p,off,id⟩,_,l,_,_,_,_,_,r,step,_,fit,eq⟩ := ok
  cases eq
  obtain ⟨_,block,_,_,limit,_⟩ := m.offset_valid step
  have range : m.range (some r) l.bytes l.align := by simpa [guard] using fit
  exact ⟨block,rfl,limit ▸ ((m.range_iff ..).mp range).2.2.1⟩

end ABI
end RegScript.CSource.Fault
