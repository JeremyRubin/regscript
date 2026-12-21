import RegScript.RV.Load.Reuse
import RegScript.RV.Copy.Request

namespace RegScript.RVReadLiterals
open RV64 Zstd Zstd.LiteralSource
open RVCopyLiterals (Lane)

set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

private theorem single_payload (payload tail : ByteArray) (base count : Nat) (tree : Huffman) :
    loadPayload payload tail 3 0 count (some tree) =
      (startBits payload).map fun bits =>
        ([(Lane.mk payload base bits count).literal tree], some tree, tail) := by
  change (do
    let stream ← (do
      let bits ← startBits payload
      pure [(Lane.mk payload base bits count).literal tree])
    pure (stream, some tree, tail)) = _
  cases startBits payload <;> rfl

/-- The returned stream is backed by the exact compressed extent. The
reader is already at the sequence bytes after the extent. -/
def Reused (r : Registers) (m after : RAM) (f src n : Nat)
    (tree : Huffman) (ss : List Segment) (tail : ByteArray) : Prop :=
  ∃ (payload : ByteArray) (count bits : Nat),
    let loaded := payloadMemory r m f src n 3 3 count payload.size
    0 < count ∧ count ≤ r 12 ∧ count < 2^31 ∧ payload.size ≤ 4000000 ∧
    3+payload.size+tail.size = n ∧
    startBits payload = some bits ∧
    ss = [(Lane.mk payload (src+3) bits count).literal tree] ∧
    CodedInput loaded (r 11) (r 13) (src+3) 3 count payload tail ∧
    after = singleMemory loaded (r 13) (src+3) count payload

theorem Reused.bounds {r : Registers} {m after : RAM} {f src n : Nat}
    {tree : Huffman} {ss : List Segment} {tail : ByteArray}
    (result : Reused r m after f src n tree ss tail) :
    0 < remaining ss ∧ remaining ss ≤ r 12 := by
  obtain ⟨_, count, _, positive, limit, _, _, _, _, rfl, _, _⟩ := result
  exact ⟨positive, limit⟩

/-- The complete linked mode-three, format-zero path with an existing
tree, including rejection of invalid sizes and missing bit markers. -/
theorem drive_reuse {r : Registers} {m : RAM} {f src : Nat} (k : Nat)
    (input : ByteArray) (tree : Huffman)
    (layout : Layout r f src input.size) (room : StreamRoom r f src input.size)
    (prior : FrameLog r m f tree.log) (live : 0 < tree.log) (small : tree.log < 2^31)
    (length : readLE m 8 (r 11+8) = input.size) (pointer : readLE m 8 (r 11) = src)
    (data : ∀ i < input.size, input[i]? = some (m (src+i)))
    (mode : byteAt input 0 % 4 = 3) (format : byteAt input 0 / 4 % 4 = 0) :
    let run := (linked readLiteralsBytes (k+132) r).drive m
    match LiteralSource.load input (r 12) (some tree) with
    | none => Returned r 0 run.1
    | some (ss, next, tail) =>
      Returned r 1 run.1 ∧ next = some tree ∧ Reused r m run.2 f src input.size tree ss tail := by
  intro run
  have result := drive_coded_load (k+54) input (some tree) layout length pointer data (by omega)
  dsimp only at result
  rw [show k+54+78 = k+132 by omega, mode, format,
    show RestrictedC.zstdLiteralProgram.compressedBytes 0 = 3 from rfl] at result
  unfold run
  generalize (linked readLiteralsBytes (k+132) r).drive m = execution at result ⊢
  split at result
  case isFalse =>
    rw [result.1]
    exact result.2
  case isTrue valid =>
    let word := little input 0 3
    let count := regenerated word 3
    let size := compressed word 3
    let payload := input.extract 3 (3+size)
    have fit : 3+size ≤ input.size := by unfold size word; omega
    have len : payload.size = size := by
      unfold payload
      rw [ByteArray.size_extract, Nat.min_eq_left fit, Nat.add_sub_cancel_left]
    have short : count < 2^31 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (by decide : 2^(4*3-2) ≤ 2^31)
    have high : word < 2^24 := by
      have eq : word = readLE m 3 src := little_read data 0 3 (by omega)
      rw [eq]
      exact read_fits m 3 src
    have limit : size ≤ 4000000 := by
      change word / 16384 ≤ 4000000
      omega
    obtain ⟨parser, j, s, after, budget, step, memory, fields, sp, fmt, frame, _, record,
      base, _, extent, same⟩ := result
    rw [if_neg (by decide : ¬(3:Nat) = 2), memory] at step
    rw [memory] at fields
    have endRun := drive_reuse_return (j-63) layout room prior live small short fit limit
      len sp fmt frame record base extent same fields
    dsimp only at endRun
    rw [show j-63+63 = j by omega, ← step] at endRun
    rw [single_payload _ _ (src+3)] at parser
    rw [parser]
    cases marker : startBits payload with
    | none =>
      rw [marker] at endRun
      exact endRun.1
    | some bits =>
      rw [marker] at endRun
      refine ⟨endRun.1, rfl, payload, count, bits, valid.2.1, valid.2.2.1, short, ?_, ?_,
        marker, rfl, ?_, ?_⟩
      · rw [len]; exact limit
      · rw [len, ByteArray.size_extract, Nat.min_self]
        exact Nat.add_sub_of_le fit
      · rw [len]; exact fields
      · rw [len]; exact endRun.2

end RegScript.RVReadLiterals
