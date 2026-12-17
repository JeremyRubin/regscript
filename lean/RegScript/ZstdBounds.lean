import Std

/-! Output accounting for the compact Zstd study in `studies/stark/zstd16`.

The input is a trace of decoded lengths and resolved distances. Ending the
block list signals the final block. The model isolates the block and sequence
loops from entropy decoding and page availability.
An exhausted trace can fail even after some output has been produced.
Neither loop depends on consuming any bits for progress. -/
namespace RegScript.ZstdBounds

structure Sequence where
  literals : Nat
  length : Nat
  distance : Nat

/-- A raw or RLE block uses its entire output length as the literal count
and has zero sequences. A compressed block declares both counts up front. -/
structure Block where
  literals : Nat
  count : Nat
  steps : List Sequence

structure Run where
  written : Nat
  attempts : Nat
  complete : Bool

/-- The count controls the loop even when a sequence consumes no bits.
A missing step represents failure while decoding the next sequence.
Distance is relative to the position *after* this sequence's literals. -/
def sequences (window pos left room : Nat) (steps : List Sequence) : Nat → Run
  | 0 => ⟨left, 0, true⟩
  | n+1 =>
    match steps with
    | [] => ⟨0, 1, false⟩
    | s :: rest =>
      if s.literals > left ∨ s.length < 3 ∨ s.length > room then ⟨0, 1, false⟩
      else if s.distance = 0 ∨ s.distance > pos + s.literals ∨ s.distance > window then
        ⟨s.literals, 1, false⟩
      else
        let width := s.literals + s.length
        let r := sequences window (pos + width) (left - s.literals) (room - s.length) rest n
        ⟨width + r.written, r.attempts + 1, r.complete⟩

/-- Successful sequences pay for their iterations with actual output.
A failing sequence can instead be charged against the initial count. -/
theorem sequences_bound (window pos left room : Nat) (steps : List Sequence) (count : Nat) :
    let r := sequences window pos left room steps count
    r.written ≤ left + room ∧ r.attempts ≤ count ∧
      (r.complete → r.attempts = count ∧ left + 3 * count ≤ r.written) := by
  induction count generalizing pos left room steps with
  | zero => simp [sequences]
  | succ n ih =>
    cases steps with
    | nil => simp [sequences]
    | cons s rest =>
      simp only [sequences]
      split
      · simp
      · split
        · simp
          omega
        · have h := ih (pos + (s.literals + s.length)) (left - s.literals)
            (room - s.length) rest
          dsimp only at h ⊢
          grind

/-- Charge the declared literals once the length and count checks pass.
The final block can fail after entering its last sequence, so the charge
need not be covered by actual output on rejection. -/
structure Report where
  written : Nat
  literals : Nat
  attempts : Nat
  blocks : Nat
  complete : Bool
  deriving DecidableEq

def block (window pos limit : Nat) (b : Block) : Report :=
  if b.literals > limit ∨ b.count > (limit - b.literals) / 3 ∨
      (b.count = 0 ∧ b.literals = 0) then
    ⟨0, 0, 0, 1, false⟩
  else
    let r := sequences window pos b.literals (limit - b.literals) b.steps b.count
    ⟨r.written, b.literals, r.attempts, 1, r.complete⟩

theorem block_bound (window pos limit : Nat) (b : Block) :
    let r := block window pos limit b
    r.blocks = 1 ∧ r.written ≤ limit ∧ r.literals + 3 * r.attempts ≤ limit ∧
      (r.complete → 0 < r.written ∧ r.literals + 3 * r.attempts ≤ r.written) := by
  simp only [block]
  split
  · simp
  · have h := sequences_bound window pos b.literals (limit - b.literals) b.steps b.count
    dsimp only at h ⊢
    grind

def blocks (window pos left : Nat) (trace : List Block) : Nat → Report
  | 0 => ⟨0, 0, 0, 0, false⟩
  | fuel+1 =>
    match trace with
    | [] => ⟨0, 0, 0, 1, false⟩
    | b :: tail =>
      let r := block window pos (min window left) b
      if !r.complete then r
      else if tail.isEmpty then { r with complete := decide (r.written = left) }
      else
        let t := blocks window (pos + r.written) (left - r.written) tail fuel
        ⟨r.written + t.written, r.literals + t.literals, r.attempts + t.attempts,
          1 + t.blocks, t.complete⟩

theorem blocks_bound (window pos left : Nat) (trace : List Block) (fuel : Nat) :
    let r := blocks window pos left trace fuel
    r.blocks ≤ fuel ∧ r.written ≤ left ∧ r.literals + 3 * r.attempts ≤ left ∧
      (r.complete → r.written = left) := by
  induction fuel generalizing pos left trace with
  | zero => simp [blocks]
  | succ fuel ih =>
    cases trace with
    | nil => simp [blocks]
    | cons b tail =>
      have h := block_bound window pos (min window left) b
      let r := block window pos (min window left) b
      have ht := ih (pos + r.written) (left - r.written) tail
      simp only [blocks]
      dsimp only [r] at h ht ⊢
      split
      · grind
      · split <;> grind

def blockLimit (size : Nat) := if size ≤ 131072 then 1 else 1 + size / 1024

def decode (size : Nat) (trace : List Block) : Report :=
  if size = 0 ∨ size > 4000000 then ⟨0, 0, 0, 0, false⟩
  else blocks (if size ≤ 131072 then size else 16384) 0 size trace (blockLimit size)

/-- Even the rejecting path can afford the final attempted sequence
and the final block header. Successful traces fill the output exactly. -/
theorem decode_bounds (size : Nat) (trace : List Block) :
    let r := decode size trace
    r.blocks ≤ blockLimit size ∧ r.written ≤ size ∧
      r.literals + 3 * r.attempts ≤ size ∧ (r.complete → r.written = size) := by
  simp only [decode]
  split
  · simp
  · apply blocks_bound

/-- A conservative table charge per attempted block covers one Huffman
table, the weight table and the three sequence tables. This counts table
setups only. It does not count the individual operations within a setup. -/
theorem max_work (size : Nat) (trace : List Block) :
    let r := decode size trace
    r.attempts ≤ size / 3 ∧ r.attempts ≤ 1333333 ∧
      r.blocks ≤ 3907 ∧ 5 * r.blocks ≤ 19535 ∧
      (size ≤ 131072 → r.attempts ≤ 43690 ∧ r.blocks ≤ 1) := by
  by_cases big : size > 4000000
  · simp [decode, big]
  · have h := decode_bounds size trace
    dsimp only [blockLimit] at h ⊢
    split at h <;> omega

-- The largest possible resident distance copies the first three bytes.
example : decode 131072 [⟨131069, 1, [⟨131069, 3, 131069⟩]⟩] =
    ⟨131072, 131069, 1, 1, true⟩ := by decide

-- A truncated second sequence is charged even though it emits no bytes.
example : decode 7 [⟨1, 2, [⟨1, 3, 1⟩]⟩] = ⟨4, 1, 2, 1, false⟩ := by decide

-- The P2 window still applies when all the earlier pages are available.
example : (decode 131076 (List.replicate 8 ⟨16384, 0, []⟩ ++
    [⟨1, 1, [⟨1, 3, 16384⟩]⟩])).complete = true := by decide

example : (decode 131076 (List.replicate 8 ⟨16384, 0, []⟩ ++
    [⟨1, 1, [⟨1, 3, 16385⟩]⟩])).complete = false := by decide

end RegScript.ZstdBounds
