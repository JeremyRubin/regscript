import RegScript.ZstdWord
import RegScript.ZstdFse
import RegScript.LiteralPrograms

/-! FSE distributions and literal sections of compact Zstd. Each successful
parser returns exactly the bytes following its section. All backward bit
streams are confined to the slice specified by their enclosing header. -/
namespace RegScript.Zstd

structure Entry where
  base : Nat
  symbol : Nat
  bits : Nat

structure Table where
  log : Nat
  entries : Array Entry

abbrev Spread := Nat → Nat → Nat → Option (List Nat)

def assemble (log : Nat) (freq : List Int) (positive rare slots : List Nat) :
    Option Table := do
  let mut symbols := Array.replicate positive.length 0
  for (pos, s) in slots.zip positive do
    symbols := symbols.setIfInBounds pos s
  let mut next := (freq.map Int.natAbs).toArray
  let mut entries := #[]
  for s in symbols ++ rare.toArray do
    let state ← next[s]?
    next := next.setIfInBounds s (state + 1)
    let bits := log - state.log2
    entries := entries.push (Entry.mk (state * 2 ^ bits - ZstdFse.size log) s bits)
  return ⟨log, entries⟩

def buildWith (spread : Spread) (log : Nat) (freq : List Int) : Option Table := do
  guard (5 ≤ log ∧ log ≤ 9)
  guard (freq.all (fun f => -1 ≤ f && f ≤ ZstdFse.size log))
  guard (2 ≤ (freq.filter (· != 0)).length)
  let positive := freq.zipIdx.flatMap fun (f, s) => List.replicate f.toNat s
  let rare := (freq.zipIdx.filterMap fun (f, s) => if f = -1 then some s else none).reverse
  guard (positive.length + rare.length = ZstdFse.size log)
  let slots ← spread log positive.length rare.length
  assemble log freq positive rare slots

def buildFse := buildWith ZstdFse.fill

def wireBuildFse := buildWith (fun log n _ => some (ZstdFse.spread log n))

theorem buildFse_eq : buildFse = wireBuildFse := by
  funext log freq
  unfold buildFse wireBuildFse buildWith
  simp only [guard]
  split <;> try rfl
  rename_i bounds
  repeat' first | rfl | split
  rename_i normalized
  rw [(ZstdFse.fill_eq bounds.1 bounds.2 normalized).1]

abbrev Build := Nat → List Int → Option Table

def forward (read : ReadBits) (input : ByteArray) (pos width : Nat) : Option Nat := do
  guard (pos + width ≤ input.size * 8)
  return read input pos width

/-- A skipped run always leaves room for the next nonzero count. -/
def zeroRun (read : ReadBits) (input : ByteArray) (pos : Nat) :
    Nat → Option (Nat × Nat)
  | 0 => none
  | fuel + 1 => do
    let skip ← forward read input pos 2
    if skip < 3 then return (skip, pos + 2)
    let (more, stop) ← zeroRun read input (pos + 2) fuel
    return (skip + more, stop)

def distribution (read : ReadBits) (input : ByteArray) (alphabet : Nat)
    (pos remaining : Nat) (counts : Array Int) : Nat → Option (List Int × Nat)
  | 0 => none
  | fuel + 1 => do
    if remaining = 0 then return (counts.toList, (pos + 7) / 8)
    guard (counts.size < alphabet)
    let width := (remaining + 1).log2
    let low ← forward read input pos width
    let more := decide (ZstdFse.threshold remaining ≤ low)
    let extra ← if more then forward read input (pos + width) 1 else some 0
    let stop := pos + width + more.toNat
    let value := ZstdFse.readCount remaining low (extra != 0)
    let counts := counts.push (Int.ofNat value - 1)
    if value = 1 then
      let (skip, stop) ← zeroRun read input stop alphabet
      guard (counts.size + skip < alphabet)
      distribution read input alphabet stop remaining (counts ++ Array.replicate skip 0) fuel
    else
      let mass := value - 1 + ZstdFse.tailSlot value
      distribution read input alphabet stop (remaining - mass) counts fuel

def readFseWith (build : Build) (read : ReadBits) (input : ByteArray)
    (maxLog alphabet : Nat) : Option (Table × ByteArray) := do
  let log := (← forward read input 0 4) + 5
  guard (log ≤ maxLog)
  let (counts, stop) ← distribution read input alphabet 4 (ZstdFse.size log) #[] (alphabet + 1)
  return (← build log counts, input.extract stop input.size)

def readFse := readFseWith buildFse

def wireReadFse := readFseWith wireBuildFse

theorem readFse_eq : readFse = wireReadFse := by
  rw [readFse, wireReadFse, buildFse_eq]

/-- Weights have two interleaved FSE states. Emit both final symbols
when the next transition would need more bits than remain. -/
def weightsLoop (read : ReadBits) (input : ByteArray) (table : Table)
    (left first second : Nat) : Nat → Option (List Nat)
  | 0 => none
  | fuel + 1 => do
    let entry ← table.entries[first]?
    if left < entry.bits then return [entry.symbol, (← table.entries[second]?).symbol]
    let (n, left) ← field read input left entry.bits
    let tail ← weightsLoop read input table left second (entry.base + n) fuel
    return entry.symbol :: tail

def readWeights (build : Build) (read : ReadBits) (input : ByteArray) :
    Option (List Nat) := do
  let (table, stream) ← readFseWith build read input 6 12
  let left ← startBits stream
  let (first, left) ← field read stream left table.log
  let (second, left) ← field read stream left table.log
  weightsLoop read stream table left first second 254

structure Code where
  symbol : UInt8
  bits : UInt8

/-- Each run is a contiguous interval in canonical code order. -/
structure Huffman where
  log : Nat
  runs : List (Nat × Code)

def weightSize (w : Nat) := if w = 0 then 0 else 2 ^ (w - 1)

def readHuffman (build : Build) (read : ReadBits) (input : ByteArray) :
    Option (Huffman × ByteArray) := do
  let header ← le input 0 1
  let count := header - 127
  let size := if header < 128 then header else (count + 1) / 2
  let payload ← slice input 1 size
  let weights ← if header < 128 then readWeights build read payload else
    some ((List.range count).map fun i =>
      let pair := byteAt payload (i / 2)
      if i % 2 = 0 then pair / 16 else pair % 16)
  guard (weights.all (· ≤ 11))
  let total := (weights.map weightSize).sum
  guard (0 < total ∧ total < 2048)
  let log := total.log2 + 1
  let rest := 2 ^ log - total
  guard (rest = 2 ^ rest.log2)
  let weights := weights ++ [rest.log2 + 1]
  let rank1 := weights.count 1
  guard (2 ≤ rank1 ∧ rank1 % 2 = 0)
  let runs := (List.range' 1 log).flatMap fun w => weights.zipIdx.filterMap fun (v, s) =>
    if v = w then some (weightSize w, Code.mk s.toUInt8 (log + 1 - w).toUInt8) else none
  return (⟨log, runs⟩, input.extract (size + 1) input.size)

abbrev Prepare := List (Nat × Code) → Nat → Option Code

open RestrictedC

private def Code.pack (c : Code) : UInt16 :=
  huffmanProgram.pack c.symbol c.bits

private def Code.unpack (p : UInt16) : Code :=
  let (symbol, bits) := huffmanProgram.unpack p
  ⟨symbol, bits⟩

private theorem Code.unpack_pack (c : Code) : Code.unpack c.pack = c := by
  cases c
  simp only [pack, unpack, HuffmanProgram.pack, HuffmanProgram.unpack,
    show huffmanProgram.symbolShift.toUInt16 = 8 from rfl,
    show huffmanProgram.widthMask.toUInt16 = 255 from rfl, Code.mk.injEq]
  constructor <;> apply UInt8.eq_of_toBitVec_eq <;> apply BitVec.eq_of_getLsbD_eq <;>
    intro i hi <;> simp [BitVec.getLsbD_setWidth, hi]
  · simp [show 8 + i < 16 by omega, show ¬8 + i < 8 by omega, show i < 16 by omega]
  · exact fun _ => BitVec.getElem_allOnes i hi

def prepareTable : Prepare := fun runs =>
  let table := (runs.flatMap fun (n, c) => List.replicate n c.pack).toArray
  fun i => table[i]?.map Code.unpack

/-- The linked decoder loads a packed halfword at this index. The
    wire table and its packed form name the same symbol and width. -/
theorem prepareTable_entry (runs : List (Nat × Code)) (i : Nat) :
    prepareTable runs i =
      (runs.flatMap fun (n, c) => List.replicate n c)[i]? := by
  have packed : (runs.flatMap fun (n, c) => List.replicate n c.pack) =
      (runs.flatMap fun (n, c) => List.replicate n c).map Code.pack := by
    simp [List.map_flatMap]
  simp only [prepareTable,List.getElem?_toArray,packed,List.getElem?_map]
  cases (runs.flatMap fun (n, c) => List.replicate n c)[i]? <;> simp [Code.unpack_pack]

private def scanRuns : Prepare
  | [], _ => none
  | (count, code) :: rest, i =>
    if i < count then some code else scanRuns rest (i - count)

/-- For every prefix, indexing the expanded 16-bit table finds exactly
the canonical code whose interval contains it. This also covers prefixes
past the end of the table and runs of length zero. -/
private theorem prepare_eq : prepareTable = scanRuns := by
  funext runs i
  rw [prepareTable_entry]
  induction runs generalizing i with
  | nil => simp [scanRuns]
  | cons head rest ih =>
    obtain ⟨n, c⟩ := head
    simp only [List.flatMap_cons, List.getElem?_append, List.length_replicate,
      List.getElem?_replicate, scanRuns]
    split
    · rfl
    · apply ih

abbrev Codes := (Nat → Option Code) → Nat → ByteArray → Nat → ByteArray → Nat →
  Option (Nat × ByteArray)

private def prefixAt (input : ByteArray) (log left : Nat) :=
  let width := min log left
  bitRead input (left - width) width * 2 ^ (log - width)

def scalar (lookup : Nat → Option Code) (log : Nat) (input : ByteArray)
    (left : Nat) (out : ByteArray) : Nat → Option (Nat × ByteArray)
  | 0 => some (left, out)
  | n + 1 => do
    let c ← lookup (prefixAt input log left)
    if c.bits.toNat ≤ 11 ∧ c.bits.toNat ≤ left then
      scalar lookup log input (left - c.bits.toNat) (out.push c.symbol) n
    else none

/-- The literal loop shifts the register after each code and indexes
with one shift. The shared field reader splits this shift in two. -/
private theorem copyIndex_eq (word used log : Nat) (small : log ≤ 11) :
    copyProgram.index word used log = lookField word used log := by
  simp only [LiteralCopy.index, copyProgram, lookField, FieldProgram.eval, FieldProgram.rest,
    fieldProgram, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show 1 + (64 - 1 - log) = 64 - log by omega]

private def chunk (lookup : Nat → Option Code) (log word left used : Nat)
    (out : ByteArray) : Nat → Option (Nat × ByteArray)
  | 0 => if used ≤ left then some (left - used, out) else none
  | n + 1 => do
    let c ← lookup (copyProgram.index word used log)
    if c.bits.toNat ≤ 11 then
      chunk lookup log word left (used + c.bits.toNat) (out.push c.symbol) n
    else none

/-- Checking the bit debit after a whole chunk rejects the same streams
as checking every symbol. A prefix after an overrun is immaterial since
subsequent codes can only increase the debit. -/
private theorem chunk_eq (lookup : Nat → Option Code) (log : Nat) (input : ByteArray)
    (left used : Nat) (out : ByteArray) (n : Nat) (limit : log ≤ 11)
    (room : used + 11 * n ≤ 57) :
    chunk lookup log (look input left) left used out n =
      if used ≤ left then scalar lookup log input (left - used) out n else none := by
  induction n generalizing used out with
  | zero => simp [chunk, scalar]
  | succ n ih =>
    have step (c : Code) (ok : c.bits.toNat ≤ 11) :=
      ih (used + c.bits.toNat) (out.push c.symbol) (by omega)
    rw [chunk, copyIndex_eq _ _ log limit]
    by_cases valid : used ≤ left
    · have peek : lookField (look input left) used log = prefixAt input log (left - used) :=
        lookField_padded _ _ _ _ (by omega) valid
      rw [if_pos valid, scalar, peek]
      cases lookup (prefixAt input log (left - used)) with
      | none => rfl
      | some c =>
        by_cases ok : c.bits.toNat ≤ 11
        · simp [ok, step c ok, Nat.sub_sub,
            show c.bits.toNat ≤ left - used ↔ used + c.bits.toNat ≤ left by omega]
        · simp [ok]
    · rw [if_neg valid]
      cases lookup (lookField (look input left) used log) with
      | none => rfl
      | some c =>
        by_cases ok : c.bits.toNat ≤ 11
        · simp [ok, step c ok, show ¬ used + c.bits.toNat ≤ left by omega]
        · simp [ok]

theorem scalar_append (lookup : Nat → Option Code) (log : Nat) (input : ByteArray)
    (left : Nat) (out : ByteArray) (a b : Nat) :
    scalar lookup log input left out (a + b) = (do
      let (left, out) ← scalar lookup log input left out a
      scalar lookup log input left out b) := by
  induction a generalizing left out with
  | zero => simp [scalar]
  | succ n ih =>
    rw [Nat.succ_add, scalar, scalar]
    cases lookup (prefixAt input log left) with
    | none => rfl
    | some c =>
      by_cases ok : c.bits.toNat ≤ 11 ∧ c.bits.toNat ≤ left
      · simp [ok, ih]
      · simp [ok]

def grouped (lookup : Nat → Option Code) (log : Nat) (input : ByteArray)
    (left : Nat) (out : ByteArray) (n : Nat) : Option (Nat × ByteArray) :=
  if n ≤ copyProgram.chunk then chunk lookup log (look input left) left 0 out n else do
    let (left, out) ← chunk lookup log (look input left) left 0 out copyProgram.chunk
    grouped lookup log input left out (n - copyProgram.chunk)
termination_by n
decreasing_by simp only [copyProgram] at *; omega

theorem grouped_eq (lookup : Nat → Option Code) (log : Nat) (input : ByteArray)
    (left : Nat) (out : ByteArray) (n : Nat) (limit : log ≤ 11) :
    grouped lookup log input left out n = scalar lookup log input left out n := by
  induction n using Nat.strongRecOn generalizing left out with
  | ind n ih =>
    rw [grouped]
    split
    · simp only [copyProgram] at *
      simp [chunk_eq lookup log input left 0 out n limit (by omega)]
    · simp only [copyProgram] at *
      rw [chunk_eq _ _ _ _ _ _ _ limit (by omega), if_pos (Nat.zero_le _), Nat.sub_zero]
      conv => rhs; rw [show n = 5 + (n - 5) by omega, scalar_append]
      cases scalar lookup log input left out 5 with
      | none => rfl
      | some result =>
        obtain ⟨l, b⟩ := result
        exact ih (n - 5) (by omega) l b

abbrev Stream := (Nat → Option Code) → Nat → ByteArray → Nat → ByteArray → Nat →
  Option ByteArray

def decodeStream (run : Codes) : Stream := fun lookup log input left out n => do
  guard (log ≤ 11)
  let (left, out) ← run lookup log input left out n
  guard (left = 0)
  return out

theorem decodeStream_eq : decodeStream grouped = decodeStream scalar := by
  funext lookup log input left out n
  unfold decodeStream guard
  split
  · rename_i limit
    rw [grouped_eq _ _ _ _ _ _ limit]
  · rfl

def decodeHuffman (prepare : Prepare) (run : Stream) (tree : Huffman)
    (input : ByteArray) (count : Nat) (four : Bool) : Option ByteArray := do
  let decode := run (prepare tree.runs) tree.log
  if !four then return ← decode input (← startBits input) .empty count
  guard (6 ≤ count)
  let segment := (count + 3) / 4
  let mut offset := 6
  let mut out := ByteArray.empty
  for i in [0:3] do
    let size ← le input (2 * i) 2
    let part ← slice input offset size
    out ← decode part (← startBits part) out segment
    offset := offset + size
  let tail := input.extract offset input.size
  decode tail (← startBits tail) out (count - 3 * segment)

def readLiteralsWith (build : Build) (prepare : Prepare) (run : Stream)
    (read : ReadBits) (input : ByteArray) (limit : Nat) (prior : Option Huffman) :
    Option (ByteArray × Option Huffman × ByteArray) := do
  let first ← le input 0 1
  let kind := first % 4
  let format := first / 4 % 4
  if kind ≤ 1 then
    let bytes := if format % 2 = 0 then 1 else (format + 3) / 2
    let count := (← le input 0 bytes) / (if bytes = 1 then 8 else 16)
    guard (count ≤ limit)
    if kind = 0 then
      return (← slice input bytes count, prior, input.extract (bytes + count) input.size)
    let value ← input[bytes]?
    return (⟨Array.replicate count value⟩, prior, input.extract (bytes + 1) input.size)
  let bytes := if format < 2 then 3 else format + 2
  let width := 4 * bytes - 2
  let sizes ← le input 0 bytes
  let count := sizes / 16 % 2 ^ width
  guard (0 < count ∧ count ≤ limit)
  let size := sizes / 2 ^ (width + 4)
  let payload ← slice input bytes size
  let (tree, stream) ← if kind = 2 then readHuffman build read payload else
    prior.map (·, payload)
  let literals ← decodeHuffman prepare run tree stream count (format != 0)
  return (literals, some tree, input.extract (bytes + size) input.size)

def readLiterals := readLiteralsWith buildFse prepareTable (decodeStream grouped)

def wireReadLiterals := readLiteralsWith wireBuildFse scanRuns (decodeStream scalar)

/-- Equivalent on arbitrary sections, including invalid streams, prior
trees, and the entire suffix containing the sequence section. -/
theorem readLiterals_eq : readLiterals = wireReadLiterals := by
  rw [readLiterals, wireReadLiterals, buildFse_eq, prepare_eq, decodeStream_eq]

-- A skipped zero frequency, two terminating FSE states, then the codes
-- 00, 01, 1, 1. The next section reuses the tree without a new header.
#guard (do
  let data := ByteArray.mk #[0x42, 0xc0, 1, 5, 0x10, 0x88, 0x1f, 0, 4, 0x47,
                             0x43, 0x40, 0, 0x47, 0]
  let (a, tree, tail) ← readLiterals bitRead data 4 none
  let (b, _, rest) ← readLiterals bitRead tail 4 tree
  return (a.data, b.data, rest.data) : Option _) == some (#[0, 1, 2, 2], #[0, 1, 2, 2], #[0])

-- Five one-bit codes use one refill. The last one-bit code peeks at
-- two bits with zero padding. A missing sixth code must still fail.
private def sixCodes (last : UInt8) :=
  readLiterals bitRead ⟨#[0x62, 0xc0, 1, 5, 0x10, 0x88, 0x1f, 0, 4, last, 0]⟩ 6 none

#guard (sixCodes 0x7f).map (fun (l, _, _) => l.data) == some #[2, 2, 2, 2, 2, 2]
#guard (sixCodes 0x3f).isNone && (sixCodes 0x5e).isNone

-- Six literals fill three two-byte segments. The last stream must have
-- a marker, but cannot have any data bits below it.
private def sixLiterals (endByte : UInt8) :=
  readLiterals bitRead ⟨#[0x66, 0, 3, 0x80, 0x10, 1, 0, 1, 0, 1, 0, 4, 4, 4, endByte, 0]⟩ 6 none

#guard (sixLiterals 1).map (fun (l, _, r) => (l.data, r.data)) == some (#[0, 0, 0, 0, 0, 0], #[0])
#guard (sixLiterals 0).isNone && (sixLiterals 2).isNone

end RegScript.Zstd
