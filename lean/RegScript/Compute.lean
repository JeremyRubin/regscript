import Std

/-! Consensus arithmetic for the declared-bank leaf. Naturals represent the checked
operand lengths and balances. Hash operations include setup. The interpreter
charges dispatch separately. -/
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
  routines : Nat
  declared : Option Nat
deriving DecidableEq, Repr

/-- The extended form starts at the otherwise compact (7,7) code.
Its count byte follows the contribution, even for an empty main. -/
def readCounts (h : Nat) (declared : Option Nat) (tail : List Byte) :
    Option (Header × List Byte) := do
  if h < 63 then return (⟨h % 8, h / 8, declared⟩, tail)
  let n :: rest := tail | none
  let banks := h - 63
  guard (banks ≥ 8 ∨ n.val ≥ 8 ∨ (banks = 7 ∧ n.val = 7))
  return (⟨banks, n.val, declared⟩, rest)

def readHeader : List Byte → Option (Header × List Byte)
  | [] => none
  | byte :: tail => do
    let h := byte.val % 128
    if byte.val < 128 then readCounts h none tail
    else
      let (amount, rest) ← readUleb 4 tail
      if amount > blockLimit then none else readCounts h (some amount) rest

def countCode (banks routines : Nat) :=
  if banks < 8 ∧ routines < 8 ∧ (banks ≠ 7 ∨ routines ≠ 7) then banks + 8 * routines
  else 63 + banks

theorem countCode_lt {banks routines : Nat} (hb : banks ≤ 64) :
    countCode banks routines < 128 := by
  unfold countCode
  split <;> omega

def countTail (banks : Nat) (routines : Byte) (tail : List Byte) :=
  if countCode banks routines.val < 63 then tail else routines :: tail

theorem read_counts_encode (banks : Nat) (routines : Byte) (declared : Option Nat) (tail : List Byte) :
    readCounts (countCode banks routines.val) declared (countTail banks routines tail) =
      some (⟨banks, routines.val, declared⟩, tail) := by
  unfold countTail countCode
  split
  · have compact : banks + 8 * routines.val < 63 := by omega
    simp [readCounts, compact, show (banks + 8 * routines.val) % 8 = banks by omega,
      show (banks + 8 * routines.val) / 8 = routines.val by omega]
  · have extended : banks ≥ 8 ∨ routines.val ≥ 8 ∨ (banks = 7 ∧ routines.val = 7) := by omega
    simp [readCounts, show ¬63 + banks < 63 by omega, extended, guard]

theorem default_header {banks : Nat} (hb : banks ≤ 64) (routines : Byte) (tail : List Byte) :
    readHeader (⟨countCode banks routines.val, by have := countCode_lt (routines := routines.val) hb; omega⟩ ::
      countTail banks routines tail) = some (⟨banks, routines.val, none⟩, tail) := by
  have small := countCode_lt (routines := routines.val) hb
  simp [readHeader, small, Nat.mod_eq_of_lt small, read_counts_encode]

theorem declared_header {banks amount : Nat} (hb : banks ≤ 64) (ha : amount ≤ blockLimit)
    (routines : Byte) (tail : List Byte) :
    readHeader (⟨128 + countCode banks routines.val, by have := countCode_lt (routines := routines.val) hb; omega⟩ ::
      (uleb amount ++ countTail banks routines tail)) =
      some (⟨banks, routines.val, some amount⟩, tail) := by
  have fits : amount < 128 ^ 4 := by unfold blockLimit at ha; omega
  have small := countCode_lt (routines := routines.val) hb
  have code : (128 + countCode banks routines.val) % 128 = countCode banks routines.val := by omega
  simp [readHeader, code, show ¬128 + countCode banks routines.val < 128 by omega, read_encode 4 amount (countTail banks routines tail) fits (by decide),
    Nat.not_lt_of_ge ha, read_counts_encode]

theorem counts_valid {code : Nat} {declared : Option Nat} {wire tail : List Byte} {hd : Header}
    (small : code < 128) (ok : readCounts code declared wire = some (hd, tail)) :
    hd.banks ≤ 64 ∧ hd.routines ≤ 255 ∧ hd.declared = declared ∧
      countCode hd.banks hd.routines = code ∧ tail.length ≤ wire.length := by
  unfold readCounts at ok
  split at ok
  · cases ok
    simp only [countCode]
    split <;> simp only [true_and] <;> omega
  · cases wire with
    | nil => contradiction
    | cons n rest =>
      simp [guard, failure] at ok
      split at ok
      · obtain ⟨rfl,rfl⟩ := ok
        have := n.isLt
        simp only [countCode, List.length_cons]
        split <;> simp only [true_and] <;> omega
      · contradiction

theorem header_valid {wire tail : List Byte} {hd : Header}
    (ok : readHeader wire = some (hd, tail)) :
    hd.banks ≤ 64 ∧ hd.routines ≤ 255 ∧ (∀ n ∈ hd.declared, n ≤ blockLimit) ∧
      tail.length < wire.length := by
  cases wire with
  | nil => contradiction
  | cons b bs =>
    have small : b.val % 128 < 128 := Nat.mod_lt _ (by decide)
    rw [readHeader] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨banks, routines, decl, _, suffix⟩ := counts_valid small ok
      exact ⟨banks,routines,by simp [decl],Nat.lt_succ_of_le suffix⟩
    · simp only [bind, Option.bind_eq_some_iff] at ok
      obtain ⟨⟨n,t⟩,read,head⟩ := ok
      split at head
      · contradiction
      next allowed =>
        obtain ⟨banks, routines, decl, _, suffix⟩ := counts_valid small head
        have shorter : t.length ≤ bs.length := by
          rw [read_canonical read, List.length_append]
          omega
        exact ⟨banks,routines,by simp [decl, Nat.le_of_not_gt allowed],
          Nat.lt_succ_of_le (Nat.le_trans suffix shorter)⟩

end RegScript.Compute
