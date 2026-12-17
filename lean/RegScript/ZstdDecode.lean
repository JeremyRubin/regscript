import RegScript.ZstdBlock

/-! Total decoding of the selector, CompactSize, P2 tape and block data.
The trace used by the work theorem is produced from these very bytes.
P2 verification here covers compression reads. The VM must separately
check the page ownership of instruction and data reads. -/
namespace RegScript.Zstd

open ZstdBounds (Block block blocks blockLimit)

structure Result where
  output : Bytes
  trace : List Block

def runBlocks (r : Readers) (pages : Placement) (window : Nat) (input : ByteArray)
    (c : Cursor) (out : Bytes) (left : Nat) : Nat → Option Result
  | 0 => none
  | fuel + 1 => do
    let limit := min window left
    let b ← readBlock r pages.isSome input c limit
    let report := block window out.size limit b.trace
    guard report.complete
    let made ← render r.copy pages b.literals out 0 b.steps
    if b.last then
      guard (b.next.offset = input.size ∧ report.written = left)
      return ⟨made, [b.trace]⟩
    let rest ← runBlocks r pages window input b.next made (left - report.written) fuel
    return ⟨rest.output, b.trace :: rest.trace⟩

private theorem run_complete {pages window input c out left fuel result}
    (ok : runBlocks executable pages window input c out left fuel = some result) :
    result.trace ≠ [] ∧ result.output.size = out.size + left ∧
      (blocks window out.size left result.trace fuel).complete := by
  induction fuel generalizing c out left result with
  | zero => simp [runBlocks] at ok
  | succ fuel ih =>
    simp [runBlocks, Option.bind_eq_some_iff, guard] at ok
    obtain ⟨b, _, done, made, renderOk, tail⟩ := ok
    have len := block_size renderOk window (min window left) done
    split at tail
    · simp [Option.bind_eq_some_iff] at tail
      obtain ⟨⟨_, final⟩, rfl⟩ := tail
      simp [blocks, done, len, final]
    · simp [Option.bind_eq_some_iff] at tail
      obtain ⟨rest, success, rfl⟩ := tail
      obtain ⟨more, size, complete⟩ := ih success
      have bound := (ZstdBounds.block_bound window out.size (min window left) b.trace).2.1
      rw [len] at complete
      simp [blocks, done, more, complete]
      omega

private def pack (xs : List WordEncoding.Byte) : ByteArray :=
  ⟨(xs.map UInt8.ofBitVec).toArray⟩

def payload (r : Readers) (h : Prefix) : Option Result :=
  let pages := if h.tape.isEmpty then none else some (pageSlot r.bits (pack h.tape))
  let window := if h.size ≤ 131072 then h.size else 16384
  runBlocks r pages window (pack h.payload) {} #[] h.size (blockLimit h.size)

def decodeWith (r : Readers) (item : ByteArray) (physical : Nat) : Option Result := do
  let 0x04 :: body := item.data.toList | none
  let h ← admit (body.map UInt8.toBitVec) physical
  payload r h

def decode (item : ByteArray) (physical : Nat) : Option ByteArray := do
  return ⟨(← decodeWith executable item physical).output⟩

/-- Equality of failures and of every decoded byte and trace, without
assuming well-formed headers, tables, entropy streams or matches. -/
theorem decode_eq (item : ByteArray) (physical : Nat) :
    decodeWith executable item physical = decodeWith wire item physical ∧
    decodeWith nativeModel item physical = decodeWith wire item physical := by
  rw [executable_eq, nativeModel_eq]
  exact ⟨rfl, rfl⟩

theorem payload_complete {body physical h result} (prefixOk : admit body physical = some h)
    (ok : payload executable h = some result) :
    result.output.size = h.size ∧ (ZstdBounds.decode h.size result.trace).complete := by
  obtain ⟨positive, cap, _⟩ := prefix_bounds prefixOk
  obtain ⟨_, size, done⟩ := run_complete ok
  simp only [ZstdBounds.decode, if_neg (show ¬(h.size = 0 ∨ h.size > 4000000) by omega)]
  exact ⟨by simpa using size, done⟩

/-- The accounting trace comes from parsing the item, with each distance
resolved and each literal section reconstructed. -/
theorem decode_bounds {item physical result}
    (ok : decodeWith executable item physical = some result) :
    let size := result.output.size
    let counts := ZstdBounds.decode size result.trace
    0 < size ∧ size ≤ 4000000 ∧ size ≤ 16 * physical ∧
    counts.complete ∧ counts.written = size ∧
    counts.literals + 3 * counts.attempts ≤ size ∧ counts.blocks ≤ 3907 := by
  unfold decodeWith at ok
  split at ok <;> try contradiction
  simp only [bind, Option.bind_eq_some_iff] at ok
  obtain ⟨h, admitted, parsed⟩ := ok
  obtain ⟨size, done⟩ := payload_complete admitted parsed
  obtain ⟨positive, cap, expansion, _⟩ := prefix_bounds admitted
  have bounds := ZstdBounds.decode_bounds h.size result.trace
  have work := ZstdBounds.max_work h.size result.trace
  dsimp only
  rw [size]
  exact ⟨positive, cap, expansion, done, bounds.2.2.2 done, bounds.2.2.1, work.2.2.1⟩

-- One RLE literal section, exact end, and a forbidden trailing byte.
#guard (decode ⟨#[4, 4, 33, 65, 0]⟩ 5).map ByteArray.data == some #[65, 65, 65, 65]
#guard (decode ⟨#[4, 4, 33, 65, 0, 0]⟩ 6).isNone

end RegScript.Zstd
