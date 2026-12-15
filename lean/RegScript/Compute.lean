import Std

/-! Consensus arithmetic for the declared-bank leaf. Naturals represent the checked
operand lengths and balances. Counts include the hash operation's setup; dispatch
and operand reads are charged by the interpreter separately. -/
namespace RegScript.Compute

def blockLimit : Nat := 4000000

def entry (decodedBytes : Nat) := (decodedBytes + 7) / 8

def blocks (bytes : Nat) := (bytes + 72) / 64

def chain (pre parts width size rounds : Nat) :=
  1 + (parts + 2 + 7) / 8 + rounds * blocks (pre + width + size)
    + ((rounds - 1) * parts + 7) / 8

def path (parentBytes depth leaf : Nat) :=
  1 + (2 + depth + 7) / 8 + (depth + leaf) * (blocks parentBytes + 1)

/-- The debit covers rehashing the entire prefix at every round, including
when extending a prepared SHA state would save a block. -/
theorem chain_covers_blocks (pre parts width size rounds : Nat) :
    rounds * blocks (pre + width + size) ≤ chain pre parts width size rounds := by
  unfold chain; omega

theorem chain_max {pre parts width size rounds : Nat}
    (hp : pre + width + size ≤ 1024) (hv : parts ≤ 62) (hr : rounds ≤ 255) :
    chain pre parts width size rounds ≤ 6313 := by
  have b : blocks (pre + width + size) ≤ 17 := by unfold blocks; omega
  have h := Nat.mul_le_mul hr b
  have k := Nat.mul_le_mul (show rounds - 1 ≤ 254 by omega) hv
  unfold chain; omega

/-- Charging the optional initial leaf as a parent covers its exact rate,
and differs by at most one tick per invocation. -/
theorem path_rounding {leafBytes size depth leaf : Nat} (hn : size ≤ 32) (hf : leaf ≤ 1) :
    let exact := 1 + (2 + depth + 7) / 8 +
      depth * (blocks (leafBytes + size) + 1) + leaf * (blocks leafBytes + 1)
    exact ≤ path (leafBytes + size) depth leaf ∧
      path (leafBytes + size) depth leaf ≤ exact + leaf := by
  have h : blocks leafBytes ≤ blocks (leafBytes + size) ∧
      blocks (leafBytes + size) ≤ blocks leafBytes + 1 := by unfold blocks; omega
  rcases (show leaf = 0 ∨ leaf = 1 by omega) with rfl | rfl <;>
    simp [path, Nat.add_mul] <;> omega

theorem path_max {pre width size depth leaf : Nat}
    (hp : pre ≤ 520) (hw : width ≤ 8) (hn : size ≤ 32)
    (hd : depth ≤ 127) (hf : leaf ≤ 1) :
    path (pre + 2 * width + 2 * size) depth leaf ≤ 1426 := by
  have b : blocks (pre + 2 * width + 2 * size) + 1 ≤ 11 := by unfold blocks; omega
  have h := Nat.mul_le_mul (show depth + leaf ≤ 128 by omega) b
  unfold path; omega

/-- Physical bytes are the serialized witness bytes of the actual presentation.
The mixed transaction counts its other inputs' default contributions as well. -/
inductive Input where
  | other (physical : Nat)
  | register (physical : Nat) (declared : Option Nat)
deriving DecidableEq, Repr

def Input.participates : Input → Bool
  | .other _ => false
  | .register .. => true

def Input.contribution : Input → Nat
  | .other bytes => 164 + bytes
  | .register bytes amount => amount.getD (164 + bytes)

def reservation (inputs : List Input) :=
  if inputs.any Input.participates then (inputs.map Input.contribution).sum else 0

/-- Debit before each step. Insufficient funds reject that step. The same
transition works for CU admissions in a block and tick debits in a transaction. -/
def debitAll : Nat → List Nat → Option Nat
  | available, [] => some available
  | available, amount :: rest =>
    if amount ≤ available then debitAll (available - amount) rest else none

theorem debitAll_exact (charges : List Nat) (available : Nat) :
    debitAll available charges =
      if charges.sum ≤ available then some (available - charges.sum) else none := by
  induction charges generalizing available with
  | nil => simp [debitAll]
  | cons head tail ih =>
    simp only [debitAll, List.sum_cons]
    by_cases enough : head + tail.sum ≤ available
    · have h₁ : head ≤ available := by omega
      have h₂ : tail.sum ≤ available - head := by omega
      simp [enough, h₁, ih, h₂, Nat.sub_sub]
    · by_cases h₁ : head ≤ available
      · have h₂ : ¬ tail.sum ≤ available - head := by omega
        simp [enough, h₁, ih, h₂]
      · simp [enough, h₁]

structure Transaction where
  inputs : List Input
  debits : List Nat

def Transaction.valid (tx : Transaction) : Bool :=
  (debitAll (4 * reservation tx.inputs) tx.debits).isSome

/-- A successful block admission accounts the full reservation of every
transaction exactly once, even when its debits use only part of it. -/
def admitBlock (txs : List Transaction) :=
  debitAll blockLimit (txs.map (fun tx => reservation tx.inputs))

theorem accepted_block_ticks {txs : List Transaction} {left : Nat}
    (admitted : admitBlock txs = some left)
    (checked : ∀ tx ∈ txs, tx.valid = true) :
    (txs.map (fun tx => tx.debits.sum)).sum ≤ 4 * (blockLimit - left) := by
  have bound (tx : Transaction) (ht : tx ∈ txs) :
      tx.debits.sum ≤ 4 * reservation tx.inputs := by
    have := checked tx ht
    simp only [Transaction.valid, debitAll_exact] at this
    split at this <;> simp_all
  have sumBound : (txs.map (fun tx => tx.debits.sum)).sum ≤
      4 * (txs.map (fun tx => reservation tx.inputs)).sum := by
    clear admitted checked
    induction txs with
    | nil => simp
    | cons head tail ih =>
      have hh := bound head (by simp)
      have rest := ih (fun tx ht => bound tx (by simp [ht]))
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega
  simp only [admitBlock, debitAll_exact] at admitted
  split at admitted <;> simp_all <;> omega

/-- Shortest unsigned LEB128 contributions fit in at most four bytes. Each
parse returns the exact remaining directory suffix. -/
abbrev Byte := Fin 256

def uleb (n : Nat) : List Byte :=
  if h : n < 128 then [⟨n, by omega⟩] else
    ⟨128 + n % 128, by omega⟩ :: uleb (n / 128)
termination_by n
decreasing_by omega

def readUleb : Nat → List Byte → Option (Nat × List Byte)
  | 0, _ | _, [] => none
  | fuel + 1, byte :: tail =>
    if byte.val < 128 then some (byte.val, tail) else do
      let (high, rest) ← readUleb fuel tail
      if high = 0 then none else some ((byte.val - 128) + 128 * high, rest)

theorem read_encode (fuel n : Nat) (tail : List Byte) (fits : n < 128 ^ fuel) (space : 0 < fuel) :
    readUleb fuel (uleb n ++ tail) = some (n, tail) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    rw [uleb]
    split <;> rename_i h
    · simp [readUleb, h]
    · have enough : 0 < fuel := by
        cases fuel with
        | zero => simp at fits; omega
        | succ => omega
      have small : n / 128 < 128 ^ fuel := by
        rw [Nat.pow_succ] at fits; omega
      have pos : n / 128 ≠ 0 := by omega
      have stop : ¬ (128 + n % 128) < 128 := by omega
      have num : n % 128 + 128 * (n / 128) = n := Nat.mod_add_div _ _
      simp [readUleb, stop, ih (n / 128) small enough, pos, num]

theorem read_canonical {fuel n : Nat} {wire rest : List Byte}
    (ok : readUleb fuel wire = some (n, rest)) : wire = uleb n ++ rest := by
  induction fuel generalizing n wire rest with
  | zero => simp [readUleb] at ok
  | succ fuel ih =>
    cases wire with
    | nil => simp [readUleb] at ok
    | cons b tail =>
      simp only [readUleb] at ok
      split at ok <;> rename_i h
      · cases ok; rw [uleb]; simp [h]
      · cases hr : readUleb fuel tail with
        | none => simp [hr] at ok
        | some pair =>
          obtain ⟨hi, suffix⟩ := pair
          simp [hr] at ok
          obtain ⟨hhi, rfl, rfl⟩ := ok
          have sub := ih hr
          have bh := b.isLt
          rw [uleb]
          split
          · omega
          · simp only [List.cons_append, List.cons.injEq]
            constructor
            · apply Fin.ext; dsimp; omega
            · have value : ((b.val - 128) + 128 * hi) / 128 = hi := by omega
              rw [value]; exact sub

structure Header where
  banks : Nat
  declared : Option Nat
deriving DecidableEq, Repr

def readHeader : List Byte → Option (Header × List Byte)
  | [] => none
  | byte :: tail => do
    let banks := byte.val % 128
    if banks > 64 then none else
      if byte.val < 128 then
        if tail.isEmpty then none else some (⟨banks, none⟩, tail)
      else do
        let (amount, rest) ← readUleb 4 tail
        if amount > blockLimit || rest.isEmpty then none else some (⟨banks, some amount⟩, rest)

theorem default_header {banks : Nat} (hb : banks ≤ 64) (firstDir : Byte) (tail : List Byte) :
    readHeader (⟨banks, by omega⟩ :: firstDir :: tail) = some (⟨banks, none⟩, firstDir :: tail) := by
  simp [readHeader, Nat.mod_eq_of_lt (show banks < 128 by omega), hb, show banks < 128 by omega]

theorem declared_header {banks amount : Nat} (hb : banks ≤ 64) (ha : amount ≤ blockLimit)
    (firstDir : Byte) (tail : List Byte) :
    readHeader (⟨128 + banks, by omega⟩ :: (uleb amount ++ firstDir :: tail)) =
      some (⟨banks, some amount⟩, firstDir :: tail) := by
  have fits : amount < 128 ^ 4 := by unfold blockLimit at ha; omega
  have bank : (128 + banks) % 128 = banks := by omega
  simp [readHeader, bank, hb, read_encode 4 amount (firstDir :: tail) fits (by decide), Nat.not_lt_of_ge ha]

end RegScript.Compute
