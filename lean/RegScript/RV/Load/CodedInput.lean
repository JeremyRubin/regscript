import RegScript.RV.Load.Input
import RegScript.RV.Load.Dispatch

namespace RegScript.RVReadLiterals
open RV64 RestrictedC Zstd Zstd.LiteralSource
open RVCopyLiterals (PlainAt)

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

structure CodedInput (m : RAM) (input lit src kind count : Nat) (payload tail : ByteArray) : Prop where
  mode : readLE m 4 (lit+8) = kind
  length : readLE m 4 (lit+12) = count
  compressed : PlainAt m src payload 0 payload.size
  cursor : readLE m 8 input = src+payload.size
  left : readLE m 8 (input+8) = tail.size
  unread : PlainAt m (readLE m 8 input) tail 0 tail.size

private theorem fields {r : Registers} {m : RAM} {f src kind bytes count size : Nat}
    {input : ByteArray} (layout : Layout r f src input.size)
    (data : ∀ i < input.size, input[i]? = some (m (src+i)))
    (mode : kind < 4) (small : count < 256^4) (fit : bytes+size ≤ input.size) :
    CodedInput (payloadMemory r m f src input.size kind bytes count size)
      (r 11) (r 13) (src+bytes) kind count (input.extract bytes (bytes+size))
        (input.extract (bytes+size) input.size) := by
  let after := payloadMemory r m f src input.size kind bytes count size
  have records := layout.records
  have endPtr := layout.endPtr
  have same (i : Nat) (hi : i < input.size) : input[i]? = some (after (src+i)) := by
    have source := layout.source
    have separate := layout.sourceLit
    unfold after payloadMemory countedMemory consume
    repeat' rw [store_outside _ _ _ _ _ (by omega)]
    rw [layout.byte _ _ (by omega) (by omega), data _ hi]
  have cursor : readLE after 8 (r 11) = src+bytes+size := by
    unfold after payloadMemory consume
    rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  have span : (input.extract bytes (bytes+size)).size = size := by
    rw [ByteArray.size_extract, Nat.min_eq_left fit, Nat.add_sub_cancel_left]
  constructor
  · unfold payloadMemory countedMemory consume initialMemory
    iterate 5 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · unfold payloadMemory consume countedMemory
    iterate 2 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ small
  · rw [span]
    refine ⟨by omega, ?_⟩
    intro j hj
    rw [Nat.zero_add, getElem?_pos _ _ (by omega), ByteArray.getElem_extract,
      Nat.add_assoc, ← same _ (by omega), getElem?_pos _ _ (by omega)]
  · rw [span]
    exact cursor
  · unfold payloadMemory consume
    rw [ByteArray.size_extract, Nat.min_self, ← Nat.sub_sub]
    exact read_store _ _ _ _ (by omega)
  · unfold after at cursor
    rw [cursor, Nat.add_assoc, ByteArray.size_extract, Nat.min_self]
    exact suffix same fit

/-- On a header or extent error the reference reader rejects and the
machine returns failure. Otherwise both reach tree selection with the
same compressed bytes and the same remaining sequence input. -/
theorem drive_coded_load {r : Registers} {m : RAM} {f src : Nat} (k : Nat)
    (input : ByteArray) (prior : Option Huffman)
    (layout : Layout r f src input.size)
    (length : readLE m 8 (r 11+8) = input.size) (pointer : readLE m 8 (r 11) = src)
    (data : ∀ i < input.size, input[i]? = some (m (src+i)))
    (coded : 1 < byteAt input 0 % 4) :
    let first := byteAt input 0
    let kind := first%4
    let format := first/4%4
    let bytes := zstdLiteralProgram.compressedBytes format
    let word := little input 0 bytes
    let count := regenerated word bytes
    let size := compressed word bytes
    let payload := input.extract bytes (bytes+size)
    let tail := input.extract (bytes+size) input.size
    let run := (linked readLiteralsBytes (k+78) r).drive m
    if bytes ≤ input.size ∧ 0 < count ∧ count ≤ r 12 ∧ size ≤ input.size-bytes then
      LiteralSource.load input (r 12) prior = loadPayload payload tail kind format count prior ∧
      ∃ j t after, k+9 ≤ j ∧
        run = (execute rv code j (if kind = 2 then 84 else 154) t).drive after ∧
        after = payloadMemory r m f src input.size kind bytes count size ∧
        CodedInput after (r 11) (r 13) (src+bytes) kind count payload tail ∧
        t 2 = f ∧ t 8 = format ∧ t 10 = r 10 ∧ t 11 = r 11 ∧ t 13 = r 13 ∧
        t 14 = src+bytes ∧ t 15 = kind ∧ t 20 = size ∧ ∀ i, fixed i → t i = r i
    else LiteralSource.load input (r 12) prior = none ∧ Returned r 0 run.1 := by
  intro first kind format bytes word count size payload tail run
  have bounds : 3 ≤ bytes ∧ bytes ≤ 5 := coded_bounds (Nat.mod_lt _ (by decide))
  have parser := load_coded input (r 12) prior coded bounds
  have positive : 1 ≤ input.size := by
    by_cases h : 1 ≤ input.size
    · exact h
    simp [byteAt, getElem?_neg input 0 (by omega : ¬0 < input.size)] at coded
  have firstByte : first = (m src).toNat := by
    simp only [first, byteAt, data 0 (by omega), Nat.add_zero, Option.getD_some]
  have mode : 1 < (m src).toNat%4 := firstByte ▸ coded
  have width : zstdLiteralProgram.compressedBytes ((m src).toNat/4%4) = bytes := by
    rw [← firstByte]
  by_cases enough : bytes ≤ input.size
  case neg =>
    have fail : ¬(bytes ≤ input.size ∧ 0 < count ∧ count ≤ r 12 ∧ size ≤ input.size-bytes) :=
      fun h => enough h.1
    rw [if_neg fail]
    refine ⟨parser.trans (if_neg fail), ?_⟩
    have backed := layout.backed
    have space := layout.lit
    have apart := layout.apart
    have reject := drive_short (k+35) layout.room layout.stack layout.record (by omega)
      length positive pointer layout.stable (by omega) (by omega) layout.ret layout.fits
    dsimp only at reject
    rw [if_pos mode, width] at reject
    unfold run
    rw [show k+35+43 = k+78 by omega] at reject
    generalize (linked readLiteralsBytes (k+78) r).drive m = execution at reject ⊢
    exact (reject (Nat.lt_of_not_ge enough)).1
  have eq : word = readLE m bytes src := little_read data 0 bytes (by omega)
  have actual := drive_coded (k := k) layout length pointer mode (by rw [width]; exact enough)
  rw [width, ← eq, ← firstByte] at actual
  unfold run
  generalize (linked readLiteralsBytes (k+78) r).drive m = execution at actual ⊢
  by_cases ok : 0 < count ∧ count ≤ r 12 ∧ size ≤ input.size-bytes
  · have valid := And.intro enough ok
    rw [if_pos valid]
    rw [if_pos ok] at actual
    obtain ⟨j, t, budget, step, regs⟩ := actual
    have small : count < 256^4 := by
      have bound : 2^(4*bytes-2) ≤ 256^4 := by
        obtain h | h | h : bytes = 3 ∨ bytes = 4 ∨ bytes = 5 := by omega
        all_goals rw [h]; decide
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) bound
    exact ⟨parser.trans (if_pos valid), j, t, _, budget, step, rfl,
      fields layout data (Nat.mod_lt _ (by decide)) small (by omega), regs⟩
  · have fail : ¬(bytes ≤ input.size ∧ 0 < count ∧ count ≤ r 12 ∧ size ≤ input.size-bytes) :=
      fun h => ok h.2
    rw [if_neg fail]
    rw [if_neg ok] at actual
    exact ⟨parser.trans (if_neg fail), actual.1⟩

end RegScript.RVReadLiterals
