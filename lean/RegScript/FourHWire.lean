import RegScript.FourH

/-! Byte-level specification of the tagged 4h program presentation. Its output
stage is the existing newest-first overlapping-copy model. The Huffman tables
here are canonical code lengths grouped by width, independent of the native
decoder's quick lookup table. -/
namespace RegScript.FourHWire

open FourH (Token Distance)
abbrev Bytes := List UInt8

structure Cursor where
  bytes : ByteArray
  bit : Nat

abbrev Read := StateT Cursor Option

/-- Integer fields consume least significant bits first. -/
def bits (n : Nat) : Read Nat := fun c => do
  guard (c.bit + n ≤ c.bytes.size * 8)
  let mut value := 0
  for i in [:n] do
    let pos := c.bit + i
    let bit := (c.bytes[pos / 8]!.toNat >>> (pos % 8)) % 2
    value := value + (bit <<< i)
  return (value, { c with bit := c.bit + n })

def padding : Read Unit := do
  let c ← get
  let left := c.bytes.size * 8 - c.bit
  guard (left < 8)
  guard ((← bits left) = 0)

abbrev Code := Array (Array Nat)

/-- The number of depth-`limit` leaves covered by nonzero code widths.
Each width-`w` symbol occupies exactly `2^(limit-w)` slots. -/
def kraftSlots (code : Code) (limit : Nat) : Nat := Id.run do
  let mut used := 0
  for w in [1:limit+1] do
    used := used + code[w]!.size * (2 ^ (limit - w))
  return used

/-- Visit symbols in numerical order, preserving their order in each row. -/
def groupRows (widths : Array Nat) (limit : Nat) (rows : Code) (symbol : Nat) :
    Nat → Option Code
  | 0 => some rows
  | left+1 => do
    let w := widths[symbol]!
    guard (w ≤ limit)
    let next := if w = 0 then rows else rows.modify w (·.push symbol)
    groupRows widths limit next (symbol+1) left

def byWidth (widths : Array Nat) (limit : Nat) : Option Code :=
  groupRows widths limit (Array.replicate (limit+1) #[]) 0 widths.size

/-- Require exact Kraft equality. Positive occupied slots at any depth
already exceed the total if the canonical tree is oversubscribed there.
Each row retains the numerical order of the symbols at that width. -/
def codeTable (widths : Array Nat) (limit : Nat) : Option Code := do
  let code ← byWidth widths limit
  if kraftSlots code limit = 2 ^ limit then some code else none

theorem codeTable_complete {widths : Array Nat} {limit : Nat} {code : Code}
    (ok : codeTable widths limit = some code) : kraftSlots code limit = 2 ^ limit := by
  cases h : byWidth widths limit with
  | none => simp [codeTable, h] at ok
  | some rows =>
    by_cases complete : kraftSlots rows limit = 2 ^ limit
    · simpa [codeTable, h, complete] using congrArg (fun c => c.map (kraftSlots · limit)) ok.symm
    · simp [codeTable, h, complete] at ok

/-- Consume exactly one bit per visited width. Once a row matches,
the numerical distance from its first code indexes its symbol. -/
def walkSymbol (code : Code) (width prefixCode first : Nat) : Nat → Read Nat
  | 0 => failure
  | left+1 => do
    let p := 2*prefixCode + (← bits 1)
    let entries := code[width]!
    if p < first + entries.size then return entries[p-first]!
    walkSymbol code (width+1) p (2*(first+entries.size)) left

/-- Read canonical Huffman prefix bits most significant first. -/
def symbol (code : Code) : Read Nat := walkSymbol code 1 0 0 (code.size-1)

def order := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

/-- Append one literal width or run, stopping immediately on a failed
field, a missing previous width, or a run beyond the two alphabets. -/
def widthStep (headerCode : Code) (widths : Array Nat) : Read (Array Nat) := do
  let s ← symbol headerCode
  if s < 16 then
    return widths.push s
  let width ← if s = 16 then liftM (m := Option) widths.back? else pure 0
  let count := (if s = 18 then 11 else 3) + (← bits (if s = 16 then 2 else if s = 17 then 3 else 7))
  guard (widths.size + count ≤ 437)
  return widths ++ Array.replicate count width

/-- At most 437 symbols can describe the two alphabets: each fills at
least one length. Runs can straddle the literal/distance boundary. -/
def readWidths (headerCode : Code) (fuel : Nat) (widths : Array Nat) : Read (Array Nat) := do
  if widths.size = 437 then return widths
  match fuel with
  | 0 => failure
  | n+1 => readWidths headerCode n (← widthStep headerCode widths)

/-- Fill the meta-width vector in the transmitted permutation order. -/
def headerWidths (i : Nat) (widths : Array Nat) : Nat → Read (Array Nat)
  | 0 => pure widths
  | left+1 => do
    let width ← bits 3
    headerWidths (i+1) (widths.set! order[i]! width) left

def tables : Read (Code × Code) := do
  let count := 4 + (← bits 4)
  let widths ← headerWidths 0 (Array.replicate 19 0) count
  let headerCode ← liftM (m := Option) (codeTable widths 7)
  let all ← readWidths headerCode 437 #[]
  let lits ← liftM (m := Option) (codeTable (all.extract 0 400) 15)
  let dists ← liftM (m := Option) (codeTable (all.extract 400 437) 15)
  return (lits, dists)

def lengthBits := #[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,8,9,10,11,12,13,14,15]
def distanceBits := #[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13,15,16,17,18,19,20,21]

def slots (start : Nat) (widths : Array Nat) : Array (Nat × Nat) := Id.run do
  let mut table := #[]
  let mut base := start
  for width in widths do
    table := table.push (base, width)
    base := base + (1 <<< width)
  return table

def lengths := slots 3 lengthBits
def distances := slots 1 distanceBits

def readSlot (table : Array (Nat × Nat)) (index : Nat) : Read Nat := do
  let (base, width) ← liftM (m := Option) table[index]?
  return base + (← bits width)

def token (lit dist : Code) : Read (Token Distance) := do
  let s ← symbol lit
  if s < 256 then return .literal (UInt8.ofNat s)
  let len ← readSlot lengths ((s - 256) % 36)
  match (s - 256) / 36 with
  | 0 => return .copy len (.new (← readSlot distances (← symbol dist)))
  | 1 => return .copy len .first
  | 2 => return .copy len .second
  | 3 => return .copy len .third
  | _ => failure

def tokens (lit dist : Code) (left : Nat) (acc : List (Token Distance)) :
    Read (List (Token Distance)) := do
  if left = 0 then
    padding
    return acc.reverse
  let t ← token lit dist
  if _h : 0 < t.width ∧ t.width ≤ left then
    tokens lit dist (left - t.width) (t :: acc)
  else failure
termination_by left
decreasing_by omega

/-- The size in the first 22 bits of a stream following the transport tag. -/
def declaredSize (item : ByteArray) : Option Nat := do
  guard (item[0]? = some 4)
  return (← bits 22 ⟨item, 8⟩).1

def readCommands (item : ByteArray) (size : Nat) : Option (List (Token Distance)) :=
  (do
    let (lit, dist) ← tables
    tokens lit dist size []).run' ⟨item, 30⟩

/-- Decode the compressed candidate after the outer P2MR raw check failed.
`physical` includes the complete serialized witness of this input. -/
def decode (item : ByteArray) (physical : Nat) : Option Bytes := do
  let size ← declaredSize item
  if item.size ≤ physical ∧ physical ≤ 4000000 ∧ size ≤ min 4000000 (16 * physical) then
    let ts ← readCommands item size
    return (← FourH.execute size {} [] ts).reverse
  else none

/-- Every accepted byte stream expands to the size encoded on the wire,
with no more output commands than bytes and within both expansion limits. -/
theorem decode_bounds {item : ByteArray} {physical : Nat} {out : Bytes}
    (ok : decode item physical = some out) :
    declaredSize item = some out.length ∧ item.size ≤ physical ∧
    physical ≤ 4000000 ∧ out.length ≤ min 4000000 (16 * physical) ∧
    ∃ ts, readCommands item out.length = some ts ∧ ts.length ≤ out.length := by
  unfold decode at ok
  cases hd : declaredSize item with
  | none => simp [hd] at ok
  | some n =>
    by_cases hl : item.size ≤ physical ∧ physical ≤ 4000000 ∧ n ≤ min 4000000 (16 * physical)
    · cases ht : readCommands item n with
      | none => simp [hd, hl, ht] at ok
      | some ts =>
        cases he : FourH.execute n {} [] ts with
        | none => simp [hd, hl, ht, he] at ok
        | some output =>
          simp [hd, hl, ht, he] at ok
          subst out
          have ⟨length, count⟩ := FourH.execution_bound he
          simpa [length] using And.intro hl.1 (And.intro hl.2.1 (And.intro hl.2.2
            (show ∃ ts', readCommands item n = some ts' ∧ ts'.length ≤ n from
              ⟨ts, ht, by simpa [length] using count⟩)))
    · simp [hd, hl] at ok

end RegScript.FourHWire
