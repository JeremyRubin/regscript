import RegScript.RV.Load.FourReturn

namespace RegScript.RVReadLiterals
open RV64 RestrictedC Zstd Zstd.LiteralSource
open RVCopyLiterals (Lane)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

private theorem bounds {word bytes : Nat} (width : 3 ≤ bytes ∧ bytes ≤ 5)
    (high : word < 256^bytes) :
    regenerated word bytes < 2^31 ∧ compressed word bytes ≤ 4000000 := by
  have low := Nat.mod_lt (word/16) (Nat.two_pow_pos (4*bytes-2))
  unfold regenerated compressed
  obtain rfl | rfl | rfl : bytes = 3 ∨ bytes = 4 ∨ bytes = 5 := by omega
  all_goals omega

/-- The input cursor, literal count and all four installed streams
are tied to the same payload. Keep the exact stores for later reads. -/
def FourLoaded (r : Registers) (m after : RAM) (f src n : Nat)
    (tree : Huffman) (ss : List Segment) (tail : ByteArray) : Prop :=
  ∃ (bytes count : Nat) (payload : ByteArray) (v : Four),
    let loaded := payloadMemory r m f src n 3 bytes count payload.size
    let width := zstdLiteralProgram.segment count
    3 ≤ bytes ∧ bytes ≤ 5 ∧ 6 ≤ count ∧ count ≤ r 12 ∧ count < 2^31 ∧
    payload.size ≤ 4000000 ∧ bytes+payload.size+tail.size = n ∧
    readFour payload count = some v ∧
    ss = (v.lanes (src+bytes) count).map (Lane.literal tree) ∧
    CodedInput loaded (r 11) (r 13) (src+bytes) 3 count payload tail ∧
    after = v.memory (segmentMemory loaded (r 13) width) (r 13) (src+bytes)

/-- The entire linked table-reuse path for nonzero formats, including
all header widths, jump failures and the final empty-stream check. -/
theorem drive_four {r : Registers} {m : RAM} {f src : Nat} (k : Nat)
    (input : ByteArray) (tree : Huffman)
    (layout : Layout r f src input.size) (room : StreamRoom r f src input.size)
    (prior : FrameLog r m f tree.log) (live : 0 < tree.log) (small : tree.log < 2^31)
    (length : readLE m 8 (r 11+8) = input.size) (pointer : readLE m 8 (r 11) = src)
    (data : ∀ i < input.size, input[i]? = some (m (src+i)))
    (mode : byteAt input 0 % 4 = 3) (format : byteAt input 0 / 4 % 4 ≠ 0) :
    let run := (linked readLiteralsBytes (k+285) r).drive m
    match LiteralSource.load input (r 12) (some tree) with
    | none => Returned r 0 run.1
    | some (ss, next, tail) =>
      Returned r 1 run.1 ∧ next = some tree ∧ FourLoaded r m run.2 f src input.size tree ss tail := by
  intro run
  have result := drive_coded_load (k+207) input (some tree) layout length pointer data (by omega)
  dsimp only at result
  rw [show k+207+78 = k+285 by omega, mode] at result
  unfold run
  generalize (linked readLiteralsBytes (k+285) r).drive m = execution at result ⊢
  split at result
  case isFalse =>
    rw [result.1]
    exact result.2
  case isTrue valid =>
    let bytes := zstdLiteralProgram.compressedBytes (byteAt input 0 / 4 % 4)
    let word := little input 0 bytes
    let count := regenerated word bytes
    let size := compressed word bytes
    let payload := input.extract bytes (bytes+size)
    have width : 3 ≤ bytes ∧ bytes ≤ 5 := coded_bounds (Nat.mod_lt _ (by decide))
    have fit : bytes+size ≤ input.size := by unfold size word bytes; omega
    have len : payload.size = size := by
      unfold payload
      rw [ByteArray.size_extract, Nat.min_eq_left fit, Nat.add_sub_cancel_left]
    have high : word < 256^bytes := by
      have eq : word = readLE m bytes src := little_read data 0 bytes (by rw [Nat.zero_add]; exact valid.1)
      rw [eq]
      exact read_fits m bytes src
    obtain ⟨short, limit⟩ := bounds width high
    obtain ⟨parser, j, s, after, budget, step, memory, fields, sp, fmt, frame, _, record,
      base, _, extent, same⟩ := result
    rw [if_neg (by decide : ¬(3:Nat) = 2), memory] at step
    rw [memory] at fields
    have endRun := drive_four_return (j-216) layout room prior live small short fit limit
      len sp (fun h => format (fmt.symm.trans h)) frame record base extent same fields
    dsimp only at endRun
    rw [show j-216+216 = j by omega, ← step] at endRun
    rw [four_payload _ _ (src+bytes) _ _ _ format] at parser
    rw [parser]
    cases parsed : readFour payload count with
    | none =>
      rw [parsed] at endRun
      exact endRun
    | some v =>
      rw [parsed] at endRun
      rw [Complete] at endRun
      have enough : 6 ≤ count := by
        apply Classical.byContradiction
        intro few
        rw [readFour_short (by omega)] at parsed
        contradiction
      refine ⟨endRun.1, rfl, bytes, count, payload, v, width.1, width.2, enough,
        valid.2.2.1, short, ?_, ?_, parsed, rfl, ?_, ?_⟩
      · rw [len]; exact limit
      · rw [len, ByteArray.size_extract, Nat.min_self]
        exact Nat.add_sub_of_le fit
      · rw [len]; exact fields
      · rw [len]; exact endRun.2

end RegScript.RVReadLiterals
