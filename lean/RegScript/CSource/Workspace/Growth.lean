import RegScript.CSource.Workspace.Recover
import RegScript.CSource.Workspace.Values

namespace RegScript.CSource.Workspace.Overflow
open RestrictedC.Verifier RestrictedC.Verifier.Workspace

structure Pool where
  slots : Nat
  width : UInt32
  cells : List (Option Nat)
  error : UInt32

def Pool.valid (t : Pool) : Prop :=
  15 ≤ t.slots ∧ t.slots ≤ 1015 ∧ t.cells.length ≤ 1015 - t.slots

def Pool.fields (t : Pool) : Store :=
  [("overflow_capacity",.num t.cells.length),("resident_slots",.num t.slots),
   ("overflow",if t.cells.isEmpty then .null else .table),("cell_width",.num t.width.toNat),
   ("error",.num t.error.toNat)]

def enter (p : Program) (t : Pool) (bytes : Nat) (i : UInt32) : Option State := do
  let st ← parameters p [.base bytes,.num i.toNat]
  return {st with fields := t.fields}

inductive Decision where
  | reuse
  | reject
  | grow (count : Nat)
  deriving Repr

private def capacity (f : Flow) : Option Decision := do
  match f with
  | .returned .null _ => return .reject
  | .next s =>
    let .num n ← s.locals.lookup "capacity" | none
    return .grow n
  | _ => none

/-- Execute the capacity guard and the scalar statements before
realloc. Only an explicit null return is a range rejection. -/
def choose (a : Allocator) (t : Pool) (bytes : Nat) (i : UInt32) : Option Decision := do
  let p ← Clang.read importedOverflow
  let s ← enter p t bytes i
  let .block [.branch test (.block growth) .absent,_,_] := p.body | none
  if (← eval a s test).truth then
    capacity (← sequence a s (growth.take 5))
  else return .reuse

def target (t : Pool) (i : UInt32) : Nat :=
  min (1015 - t.slots) (max (i.toNat + 1)
    (if t.cells.length = 0 then 8 else 2 * t.cells.length))

theorem target_bounds {t : Pool} (valid : t.valid) {i : UInt32}
    (grow : t.cells.length ≤ i.toNat) (inside : i.toNat < 1015 - t.slots) :
    let n := target t i
    t.cells.length < n ∧ i.toNat < n ∧ n ≤ 1015 - t.slots ∧ 8*n ≤ 8000 := by
  unfold Pool.valid at valid
  unfold target
  split <;> omega

set_option maxRecDepth 8192

private def frame (t : Pool) (bytes : Nat) (i : UInt32) : State :=
  {params := [("w",.base bytes),("index",.num i.toNat)], fields := t.fields}

private def growthCode : List Stmt :=
  match (code rsOverflowData).body with
  | .block [.branch _ (.block growth) .absent,_,_] => growth.take 5
  | _ => []

private def remaining (a : Allocator) (s : State) (skip : Nat) :=
  (sequence a s (growthCode.drop skip)).bind capacity

private def step (a : Allocator) (skip : Nat) (m : Option Flow) :=
  (m.bind fun
    | .next st => sequence a st (growthCode.drop skip)
    | .returned v st => some (Flow.returned v st)).bind capacity

private theorem guard_eq (a : Allocator) (t : Pool) (bytes : Nat) (i : UInt32) :
    choose a t bytes i =
      if (Value.num (decide (i.toNat % 2^64 ≥ t.cells.length)).toNat).truth then
        remaining a (frame t bytes i) 0
      else some .reuse := by
  rw [choose,overflow_recovered]
  rfl

private def limitWord (slots : Nat) := ((1015 + 2^32 - slots % 2^32) % 2^32) % 2^64

private def put (s : State) (name : String) (n : Nat) :=
  {s with locals := (name,.num n) :: s.locals}

private theorem limit_eq (a : Allocator) (t : Pool) (bytes : Nat) (i : UInt32) :
    let n := limitWord t.slots
    let s := put (frame t bytes i) "limit" n
    remaining a (frame t bytes i) 0 = step a 2
      (if (Value.num (decide (i.toNat % 2^64 ≥ n)).toNat).truth
       then some (.returned .null s) else some (.next s)) := by
  rfl

private def initial (n : Nat) :=
  if (Value.num n).truth then (2 * n) % 2^64 else 8

private theorem initial_eq (a : Allocator) (t : Pool) (bytes : Nat) (i : UInt32) (n : Nat) :
    let s := put (frame t bytes i) "limit" n
    remaining a s 2 = remaining a (put s "capacity" (initial t.cells.length)) 3 := by
  intro s
  let q : Option Value :=
    if (Value.num t.cells.length).truth then some (.num ((2 * t.cells.length) % 2^64))
    else some (.num 8)
  have h : remaining a s 2 = step a 3 (q.bind fun v =>
      some (.next {s with locals := ("capacity",v) :: s.locals})) := by rfl
  rw [h]
  unfold q initial
  split <;> rfl

private def indexWord (i : UInt32) := ((i.toNat + 1) % 2^32) % 2^64

private theorem bump_eq (a : Allocator) (t : Pool) (bytes : Nat) (i : UInt32) (limit n : Nat) :
    let s := put (put (frame t bytes i) "limit" limit) "capacity" n
    remaining a s 3 = step a 4
      (if (Value.num (decide (n ≤ i.toNat % 2^64)).toNat).truth then
         some (.next (put s "capacity" (indexWord i)))
       else some (.next s)) := by
  rfl

private def overwritten (s : State) (limit : Nat) (old : Option Nat) :=
  let base := put s "limit" limit
  match old with
  | none => base
  | some n => put base "capacity" n

private theorem clamp_eq (a : Allocator) (s : State) (limit n : Nat) (old : Option Nat) :
    let st := put (overwritten s limit old) "capacity" n
    remaining a st 4 = some (.grow (min limit n)) := by
  intro st
  have h : remaining a st 4 = step a 5
      (if (Value.num (decide (n > limit)).toNat).truth then
        some (.next (put st "capacity" limit)) else some (.next st)) := by
    cases old <;> rfl
  rw [h]
  by_cases larger : n > limit
  · rw [Nat.min_eq_left (by omega : limit ≤ n),decide_eq_true larger]
    rfl
  · rw [Nat.min_eq_right (by omega : n ≤ limit),decide_eq_false larger]
    rfl

private theorem initial_exact {n : Nat} (bound : n ≤ 1000) :
    initial n = if n = 0 then 8 else 2*n := by
  unfold initial
  rw [Nat.mod_eq_of_lt (by omega : 2*n < 2^64)]
  cases n <;> rfl

private theorem limit_exact {n : Nat} (bound : n ≤ 1015) :
    limitWord n = 1015 - n := by
  unfold limitWord
  rw [Nat.mod_eq_of_lt (by omega : n < 2^32),
    show 1015 + 2^32 - n = 1015 - n + 2^32 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : 1015 - n < 2^32), Nat.mod_eq_of_lt (by omega)]

private theorem index_exact {i : UInt32} (bound : i.toNat < 1015) :
    indexWord i = i.toNat + 1 := by
  unfold indexWord
  rw [Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2^32),Nat.mod_eq_of_lt (by omega)]

theorem choose_eq (a : Allocator) (t : Pool) (valid : t.valid) (bytes : Nat) (i : UInt32) :
    choose a t bytes i = some
      (if i.toNat < t.cells.length then .reuse
       else if i.toNat ≥ 1015 - t.slots then .reject
       else .grow (target t i)) := by
  obtain ⟨lo,hi,room⟩ := valid
  have cast : i.toNat % 2^64 = i.toNat := Nat.mod_eq_of_lt (by have := i.toNat_lt; omega)
  rw [guard_eq,cast]
  by_cases reuse : i.toNat < t.cells.length
  · rw [decide_eq_false (by omega : ¬i.toNat ≥ t.cells.length),if_pos reuse]
    rfl
  rw [decide_eq_true (by omega : i.toNat ≥ t.cells.length),if_neg reuse]
  change remaining a (frame t bytes i) 0 = _
  rw [limit_eq]
  rw [limit_exact hi,cast]
  by_cases past : i.toNat ≥ 1015 - t.slots
  · rw [if_pos past,decide_eq_true past]
    rfl
  rw [if_neg past,decide_eq_false past]
  change remaining a (put (frame t bytes i) "limit" (1015 - t.slots)) 2 = _
  rw [initial_eq]
  rw [bump_eq]
  rw [cast,index_exact (by omega)]
  unfold target
  rw [← initial_exact (by omega : t.cells.length ≤ 1000)]
  by_cases bump : initial t.cells.length ≤ i.toNat
  · rw [decide_eq_true bump,Nat.max_eq_left (by omega : initial t.cells.length ≤ i.toNat+1)]
    exact clamp_eq a (frame t bytes i) _ _ (some (initial t.cells.length))
  · rw [decide_eq_false bump,Nat.max_eq_right (by omega : i.toNat + 1 ≤ initial t.cells.length)]
    exact clamp_eq a (frame t bytes i) _ _ none

end RegScript.CSource.Workspace.Overflow
