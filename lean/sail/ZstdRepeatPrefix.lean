import ZstdInvoke

/-! Short compact Zstd bodies encoding a single run of 3 to 31 bytes.
  Three payload bytes fit the prefix reader's size bound. The literal
  count and RLE kind fit in a one-byte literals header. -/
namespace RegScript.RV64.SailProof.ZstdOp

open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def repeatBody (n : Nat) (b : Byte) : List Byte :=
  [BitVec.ofNat 8 n, BitVec.ofNat 8 (8*n+1), b, 0]

structure RepeatEntry (domain : Nat → Prop) (v : Registers) (m : RAM) (b : Byte) : Prop
    extends DirectEntry domain v where
  source : Source domain v m (repeatBody (v 14) b)
  minSize : 3 ≤ v 14
  maxSize : v 14 ≤ 31
  roomBelow : 960 ≤ inner v
  scratch : Mapped domain 960 (inner v-960)
  dataAbove : v 2 ≤ v 11
  outputAbove : v 2 ≤ v 13
  outputFits : v 13+v 14 ≤ 2^64
  buffer : Mapped domain (v 14) (v 13)

variable {domain : Nat → Prop} {w v : Registers} {m : RAM} {b : Byte}

theorem RepeatEntry.prefixOk (h : RepeatEntry domain v m b) :
    prefixResult (v 11) (repeatBody (v 14) b) = v 14 := by
  have := h.minSize
  have := h.maxSize
  have := h.dataAbove
  have := h.space
  have nz : v 14 ≠ 0 := by omega
  have bits : RestrictedC.prefixProgram.tapeBits (v 14) Zstd.Native.slots Zstd.Native.page = 0 := by
    change (if 131072 < v 14 then _ else 0) = _
    rw [if_neg (by omega)]
  have cap : v 14 ≤ Zstd.Native.maximum := by change v 14 ≤ 4000000; omega
  have resident : v 14 ≤ Zstd.Native.slots * Zstd.Native.page := h.small
  have len : (repeatBody (v 14) b).length < Zstd.Native.maximum := by change 4 < 4000000; decide
  let tail : List Byte := [BitVec.ofNat 8 (8*v 14+1), b, 0]
  have parsed : Zstd.Native.prefixLength (repeatBody (v 14) b) = some (v 14, tail) := by
    have byte : (BitVec.ofNat 8 (v 14)).toNat = v 14 := Nat.mod_eq_of_lt (by omega)
    simp [Zstd.Native.prefixLength, RestrictedC.prefixProgram, guard, repeatBody, tail, byte,
      show v 14 < 253 by omega, show v 14 ≠ 255 by omega]
  rw [prefixResult, if_neg (by omega), Zstd.Native.readPrefix, guard, if_pos len, parsed]
  change RVPrefix.value (Zstd.Native.finishPrefix (v 14) tail) = _
  simp [Zstd.Native.finishPrefix, RVPrefix.value, bits, cap, nz, resident,
    RestrictedC.PrefixProgram.tapeBytes, show RestrictedC.prefixProgram.byteBits = 8 by rfl,
    guard, show tail.length = 3 by rfl, show 3 ≤ v 14 by omega]

structure RepeatLayout (v : Registers) (a : RAM) (b : Byte) : Prop where
  ptr : readLE a 8 (inner v+136) = v 11+1
  len : readLE a 8 (inner v+144) = 3
  dst : readLE (frameRAM v a) 8 (stack v+8) = v 13
  pos : readLE (frameRAM v a) 4 (stack v+16) = 0
  tape : readLE (frameRAM v a) 8 (stack v+24) = 0
  header : readLE (frameRAM v a) 1 (v 11+1) = 8*v 14+1
  symbol : (frameRAM v a (v 11+2)).toNat = b.toNat
  last : readLE (frameRAM v a) 1 (v 11+3) = 0

theorem RepeatEntry.layout (h : RepeatEntry domain v m b) (w : Registers) :
    RepeatLayout v (parsed v w m (repeatBody (v 14) b)) b := by
  have := h.top
  have := h.innerTop
  have := h.dataAbove
  have := h.maxSize
  have := h.minSize
  have fits : v 11+4 < 2^64 := h.source.fits
  let z := parsed v w m (repeatBody (v 14) b)
  let p := inner v+136
  let tape := stack v+24
  let ptr := storeLE (setup v w m) 8 p (v 11+1)
  let len := storeLE ptr 8 (p+8) 3
  have events : z = storeLE len 8 tape 0 := by
    unfold z
    rw [parsed, RVPrefix.events.eq_def, if_neg (by omega),
      if_neg (by change ¬4 ≥ 4000000; decide)]
    unfold repeatBody
    dsimp only
    rw [RVPrefix.tagEvents, show (BitVec.ofNat 8 (v 14)).toNat = v 14 from
      Nat.mod_eq_of_lt (by omega), if_neg (by omega), if_pos (by omega)]
    rfl
  have keep (i : Nat) (lo : stack v ≤ i) (away : i < stack v+24 ∨ stack v+32 ≤ i) :
      frameRAM v z i = direct v m i := by
    rw [frameRAM.keep (.inr (by omega)), events]
    unfold len ptr p tape
    rw [store_outside _ _ _ _ _ away, store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega), setup.keep h.toDirectEntry (.inr lo)]
  have data (i : Nat) (lo : v 11 ≤ i) : frameRAM v z i = m i :=
    (keep i (by omega) (by omega)).trans (direct.keep (.inr (by omega)) h.space)
  obtain ⟨base, pos, _⟩ := direct.words (m := m) h.toEntry h.small
  change RepeatLayout v z b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [events]
    refine Eq.trans (read_same (other := ptr) _ _ ?_) (read_store _ _ _ _ (by omega))
    intro i lo hi
    unfold tape len p
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  · rw [events]
    refine Eq.trans (read_same (other := len) _ _ ?_) (read_store _ _ _ _ (by decide))
    intro i lo hi
    unfold tape
    exact store_outside _ _ _ _ _ (by omega)
  · exact (read_same _ _ (fun i lo hi => keep i (by omega) (by omega))).trans base
  · exact (read_same _ _ (fun i lo hi => keep i (by omega) (by omega))).trans pos
  · rw [events]
    refine Eq.trans (read_same (other := storeLE len 8 tape 0) _ _ ?_) (read_store _ _ _ _ (by decide))
    exact fun i lo hi => frameRAM.keep (.inr (by omega))
  · have b1 := h.source.bytes 1 (BitVec.ofNat 8 (8*v 14+1)) rfl
    rw [readLE, data _ (by omega), b1,
      show (BitVec.ofNat 8 (8*v 14+1)).toNat = 8*v 14+1 from Nat.mod_eq_of_lt (by omega)]
    simp [readLE]
  · rw [data _ (by omega)]
    exact h.source.bytes 2 b rfl
  rw [readLE, data _ (by omega), h.source.bytes 3 0 rfl]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
