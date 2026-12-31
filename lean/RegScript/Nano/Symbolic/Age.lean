import RegScript.Nano.Symbolic.Bank
import RegScript.SLHFields

namespace RegScript.NanoBase.Symbolic
open ShaMessage Std.Tactic.BVDecide ReleaseControl

def selected (word : Value) (i : Nat) : Predicate :=
  if i < 256^8 then equal word.reverse ((VM.bigEndian i 8).map literal) else .const false

theorem selected_eq (word : Value) (size : word.length = 8)
    (a : BVExpr.Assignment) (i : Nat) :
    (selected word i).eval a = true ↔ VM.unsigned (word.map (byte a)).reverse = i := by
  have len : (word.map (byte a)).reverse.length = 8 := by simp [size]
  have bound := VM.unsigned_lt (word.map (byte a)).reverse
  rw [len] at bound
  unfold selected
  split
  · rename_i fits
    have cancel : byte a ∘ literal = id := by funext x; rfl
    rw [equal_eq,List.map_reverse,List.map_map,cancel,List.map_id]
    constructor
    · intro h
      rw [h,VM.unsigned_bigEndian _ _ fits]
    · intro h
      rw [← h,← len,VM.bigEndian_unsigned]
  · change false = true ↔ _
    simp only [Bool.false_eq_true, false_iff]; omega

/-- Only live slots can be selected. The continuation for any other
age must reject, even if the age itself fits in a 64-bit word. -/
def choose (word : Value) (f : Nat → Paths α) : List Nat → Paths α
  | [] => .reject
  | i::is => .split (selected word i) (f i) (choose word f is)

theorem choose_eq (word : Value) (size : word.length = 8) (env : BVExpr.Assignment)
    (f : Nat → Paths α) (is : List Nat) :
    (choose word f is).eval env =
      let k := VM.unsigned (readValue env word).reverse
      if k ∈ is then (f k).eval env else none := by
  induction is with
  | nil => simp [choose,Paths.eval]
  | cons i is ih =>
    simp only [choose,Paths.eval,selected_eq word size,ih,readValue,List.mem_cons]
    split
    · rename_i eq
      simp [eq]
    · rename_i ne
      by_cases mem : VM.unsigned (List.map (byte env) word).reverse ∈ is <;> simp [ne,mem]

def indexed (os : List Nat) (code : UInt8) (extra count : Nat) (s : State)
    (f : Nat → Paths α) : Paths α :=
  if 0xc0 ≤ code.toNat ∧ code.toNat < 0xcf then
    match source os (code.toNat-0xc0).toUInt8 s with
    | none => .reject
    | some word =>
      if word.length = 8 then choose word f (List.range count) else .reject
  else
    match ReleaseMachine.bankAge os.head? code extra {} with
    | none => .reject
    | some (i,_) => f i

private theorem static_age (ord : Option Nat) (code : UInt8) (extra : Nat)
    (fixed : ¬ (0xc0 ≤ code.toNat ∧ code.toNat < 0xcf)) (t : ReleaseMachine.State) :
    ReleaseMachine.bankAge ord code extra t =
      (ReleaseMachine.bankAge ord code extra {}).map (fun p => (p.1,t)) := by
  unfold ReleaseMachine.bankAge
  simp only [if_neg fixed]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  cases ord with
  | none => rfl
  | some i =>
    have lift (u : ReleaseMachine.State) :
        (liftM (some i) : ReleaseMachine.Op Nat) u = some (i,u) := rfl
    simp only [bind,StateT.bind,lift,Option.bind_some,guard]
    split
    · rfl
    split
    · split <;> rfl
    · split <;> rfl

theorem indexed_eq (os : List Nat) (code : UInt8) (extra count : Nat)
    {env : BVExpr.Assignment} {ctx : VM.Context} {s : State} {t : ReleaseMachine.State}
    (h : Represents env ctx s t) (f : Nat → Paths α)
    (outside : ∀ k, count ≤ k → (f k).eval env = none)
    {R : α → β → Prop} (g : Nat → ReleaseMachine.State → Option β)
    (step : ∀ k, Option.Rel R ((f k).eval env) (g k t)) :
    Option.Rel R ((indexed os code extra count s f).eval env)
      ((ReleaseMachine.bankAge os.head? code extra t).bind fun z => g z.1 z.2) := by
  unfold indexed
  split
  · rename_i reg
    unfold ReleaseMachine.bankAge
    simp only [if_neg (show ¬ code.toNat < 0x40 by omega),
      if_neg (show ¬ (0xf0 ≤ code.toNat ∧ code.toNat ≤ 0xf7) by omega),
      if_neg (show code.toNat ≠ 0xff by omega),if_pos reg,bind,StateT.bind,source_eq os _ h]
    cases source os (code.toNat-0xc0).toUInt8 s with
    | none => exact .none
    | some word =>
      simp only [Option.map_some,Option.bind_some,guard,readValue,List.length_map]
      split
      · rename_i size
        rw [choose_eq _ size]
        simp only [List.mem_range,readValue]
        have next := step (VM.unsigned (word.map (byte env)).reverse)
        split
        · exact next
        · rename_i invalid
          rw [outside _ (Nat.le_of_not_lt invalid)] at next
          exact next
      · exact .none
  · rename_i fixed
    rw [static_age _ _ _ fixed t]
    cases ReleaseMachine.bankAge os.head? code extra {} with
    | none => exact .none
    | some pair => exact step pair.1

def withAge (os : List Nat) (age : BankAge) (count : Nat) (s : State)
    (f : Nat → State → Paths α) : Paths α :=
  match age with
  | .indexed code extra => indexed os code extra count s (fun k => f k s)
  | .cursor sel n =>
    match move sel n s with
    | none => .reject
    | some (k,u) => f k u

theorem withAge_eq (os : List Nat) (age : BankAge) (count : Nat)
    {env : BVExpr.Assignment} {ctx : VM.Context} {s : State} {t : ReleaseMachine.State}
    (h : Represents env ctx s t) (f : Nat → State → Paths α)
    (outside : ∀ k, count ≤ k → (f k s).eval env = none)
    {R : α → β → Prop} (g : Nat → ReleaseMachine.State → Option β)
    (step : ∀ k x y, Represents env ctx x y → Option.Rel R ((f k x).eval env) (g k y)) :
    Option.Rel R ((withAge os age count s f).eval env)
      ((ReleaseMachine.resolveAge os.head? age t).bind fun z => g z.1 z.2) := by
  cases age with
  | indexed code extra => exact indexed_eq os code extra count h _ outside g (fun k => step k _ _ h)
  | cursor sel n =>
    have moved := move_eq sel n h
    rw [withAge,ReleaseMachine.resolveAge]
    generalize move sel n s = m at moved ⊢
    generalize ReleaseMachine.moveCursor sel n t = p at moved ⊢
    cases moved with
    | none => exact .none
    | some hmove =>
      rename_i x y
      obtain ⟨a,u⟩ := x
      obtain ⟨b,v⟩ := y
      obtain ⟨eq,rel⟩ := hmove
      change a = b at eq
      subst b
      exact step a u v rel

end RegScript.NanoBase.Symbolic
