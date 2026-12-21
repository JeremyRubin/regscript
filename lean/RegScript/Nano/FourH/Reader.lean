import RegScript.Nano.FourH.RawField

namespace RegScript.NanoBase.Auth.Stream
open FourHWire (Cursor Read Code)

/-- A read-only decoder fragment may reject or continue at a static
instruction target. Its continuation may mutate any part of the
frame. Subreaders share their input pins and physical table rows. -/
abbrev Reader (frame : Nat) (α : Type) := Nat → (α → Nat → Body frame) → Body frame

def unit (a : α) : Reader frame α := fun pos k => k a pos
def reject : Reader frame α := fun _ _ => .reject
def bindR (a : Reader frame α) (b : α → Reader frame β) : Reader frame β :=
  fun pos k => a pos fun v end_ => b v end_ k

def Correct (bs : ByteArray) (f : Frame frame) (a : Reader frame α) (r : Read α) : Prop :=
  (∀ pos k, run (a pos k) f = (r ⟨bs,pos⟩).bind (fun (v,c) => run (k v c.bit) f)) ∧
  (∀ pos v c, r ⟨bs,pos⟩ = some (v,c) → c.bytes = bs)

theorem unit_eq (bs : ByteArray) (f : Frame frame) (v : α) :
    Correct bs f (unit v) (pure v) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro pos v' c eq
  change some (v, (⟨bs,pos⟩ : Cursor)) = some (v',c) at eq
  cases eq; rfl

theorem reject_eq (bs : ByteArray) (f : Frame frame) :
    Correct bs f (reject (α := α)) failure := ⟨fun _ _ => rfl, fun _ _ _ h => by cases h⟩

theorem bind_eq {bs : ByteArray} {f : Frame frame} {a : Reader frame α} {r : Read α}
    {b : α → Reader frame β} {s : α → Read β}
    (first : Correct bs f a r) (later : ∀ v, Correct bs f (b v) (s v)) :
    Correct bs f (bindR a b) (r >>= s) := by
  constructor
  · intro pos k
    rw [bindR,first.1]
    change _ = ((r ⟨bs,pos⟩).bind (fun (v,c) => s v c)).bind _
    cases h : r ⟨bs,pos⟩ with
    | none => rfl
    | some x =>
      obtain ⟨v,⟨raw,p⟩⟩ := x
      have e := first.2 _ _ _ h
      change raw = bs at e
      subst raw
      exact (later v).1 p k
  · intro pos v c
    change ((r ⟨bs,pos⟩).bind (fun (x,c') => s x c')) = some (v,c) → _
    cases h : r ⟨bs,pos⟩ with
    | none => intro eq; cases eq
    | some x =>
      obtain ⟨x,⟨raw,p⟩⟩ := x
      have e := first.2 _ _ _ h
      change raw = bs at e
      subst raw
      exact (later x).2 p v c

def field (raw : Fin (8*bytes) → Fin frame) (w : Nat) : Reader frame Nat := fun pos => RawField.take raw pos w

theorem field_eq (bs : ByteArray) (f : Frame frame) (raw : Fin (8*bs.size) → Fin frame)
    (input : ∀ p, f (raw p) = Symbol.bitAt bs p.val) (w : Nat) (narrow : w ≤ 25) :
    Correct bs f (field raw w) (FourHWire.bits w) := by
  refine ⟨fun pos k => RawField.take_eq bs raw pos w narrow k f input, ?_⟩
  intro pos v c h
  rw [FourHNative.bits_eq_peek _ narrow] at h
  split at h
  · cases h; rfl
  · cases h

private theorem walk_bytes (g : Code) (left w p first : Nat) (cur after : Cursor) (s : Nat)
    (ran : FourHWire.walkSymbol g w p first left cur = some (s,after)) : after.bytes = cur.bytes := by
  induction left generalizing cur w p first with
  | zero => cases ran
  | succ left ih =>
    simp only [FourHWire.walkSymbol,bind,StateT.bind] at ran
    cases cur with
    | mk bs at_ =>
      rw [Symbol.oneBit] at ran
      split at ran <;> simp only [Option.bind_some,Option.bind_none] at ran
      · split at ran
        · cases ran; rfl
        · apply ih _ _ _ _ ran
      · cases ran

def symbol (wires : GroupedSymbol.Wires frame n lim bytes) (cap : Nat) : Reader frame Nat :=
  fun pos => GroupedSymbol.read wires pos cap

def boundedSymbol (g : Code) (cap : Nat) : Read Nat := do
  let v ← FourHWire.symbol g
  if v < cap then return v else failure

theorem symbol_eq (bs : ByteArray) (f : Frame frame) (wires : GroupedSymbol.Wires frame n lim bs.size)
    (g : Code) (rep : GroupedSymbol.Represents (bs := bs) wires g f) (cap : Nat) :
    Correct bs f (symbol wires cap) (boundedSymbol g cap) := by
  constructor
  · intro pos k
    rw [symbol,GroupedSymbol.read_eq wires g f rep]
    change _ = ((FourHWire.symbol g ⟨bs,pos⟩).bind (fun (v,c) => ((if v < cap then pure v else failure) : Read Nat) c)).bind _
    cases FourHWire.symbol g ⟨bs,pos⟩ with
    | none => rfl
    | some x => obtain ⟨v,c⟩ := x; by_cases live : v < cap <;> simp [live] <;> rfl
  · intro pos v c
    change ((FourHWire.symbol g ⟨bs,pos⟩).bind (fun (v,c) => ((if v < cap then pure v else failure) : Read Nat) c)) = some (v,c) → _
    cases h : FourHWire.symbol g ⟨bs,pos⟩ with
    | none => intro eq; cases eq
    | some x =>
      obtain ⟨u,cur⟩ := x
      simp only [Option.bind_some]
      split
      · intro eq; cases eq; exact walk_bytes _ _ _ _ _ _ _ _ h
      · intro eq; cases eq

end RegScript.NanoBase.Auth.Stream
