import Zstd.Build.First
import ZstdRepeatRun

/-! Reconstruct the LL table storage from the direct decoder's arguments.
    The compressed block, reader and builder use 848 + 208 + 112 bytes
    below the decoder stack. Its local Frame stores the original work
    pointer, and none of the prefix or frame writes reaches rodata. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

structure DirectStorage (domain : Nat → Prop) (v : Registers) (m : RAM) : Prop where
  room : 1168 ≤ inner v
  stack : Mapped domain 1168 (inner v-1168)
  above : v 2 ≤ v 10
  table : Mapped domain 2048 (v 10)
  dest : v 10+2048+3 < 2^64
  separate : v 10+2048 ≤ v 11 ∨ v 11+v 12 ≤ v 10
  rom : Link.Rodata domain dataAddress rodata m
  below : dataAddress+rodata.length ≤ inner v-1168

structure Block.FirstLayout (domain : Nat → Prop) (u : Registers) (a : RAM) : Prop where
  space : Block.FirstStorage domain u a
  rom : Link.Rodata domain dataAddress rodata a
  away : dataAddress+rodata.length ≤ Block.sp u ∨ u 2 ≤ dataAddress
  defaultAway : dataAddress+rodata.length ≤ Block.sp u-128 ∨ u 2 ≤ dataAddress
  logOut : u 10+16 ≤ dataAddress ∨ dataAddress+rodata.length ≤ u 10+12
  tableOut : readLE a 8 (u 10)+256 ≤ dataAddress ∨
    dataAddress+rodata.length ≤ readLE a 8 (u 10)

variable {domain : Nat → Prop} {v w u : Registers} {m a : RAM} {body : List Byte}

theorem frameRAM.work (h : Entry domain v) (a : RAM) :
    readLE (frameRAM v a) 8 (inner v+96) = v 10 := by
  let base := storeLE (recent v a) 8 (inner v+96) (v 10)
  refine (read_same (other := base) _ _ ?_).trans (read_store _ _ _ _ (h.fits 10))
  intro i lo hi
  rw [frameRAM,store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega)]

private theorem parsed.below (h : LiteralEntry domain v m body) (w : Registers)
    {i : Nat} (low : i < inner v) :
    frameRAM v (parsed v w m (sizeField (v 14) ++ body)) i = m i := by
  have := h.top
  have := h.innerTop
  have := h.dataAbove
  have base : readLE (setup v w m) 8 (inner v+136) = v 11 := by
    unfold setup
    dsimp only
    rw [read_same (other := storeLE (applyStores (Spill.saves w (inner v) decodeSlots)
      (direct v m)) 8 (inner v+136) (v 11)) _ _
      (fun i lo hi => store_outside _ _ _ _ _ (by omega))]
    exact read_store _ _ _ _ (h.fits 11)
  have len : readLE (setup v w m) 8 (inner v+136+8) = (sizeField (v 14) ++ body).length :=
    (read_store _ _ _ _ (h.fits 12)).trans h.source.length
  have backing : ∀ j b, (sizeField (v 14) ++ body)[j]? = some b →
      (setup v w m (v 11 + j)).toNat = b.toNat := by
    intro j b mem
    rw [setup.keep h.toDirectEntry (.inr (by omega)),direct.keep (.inr (by omega)) h.space]
    exact h.source.bytes j b mem
  have keep := (RVPrefix.memory _ _ (stack v+24) _ h.source.fits
    (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) base len backing).2
  rw [frameRAM.keep (.inl (by omega))]
  exact (keep i (.inl (by omega)) (.inl (by omega))).trans
    ((setup.keep h.toDirectEntry (.inl low)).trans (direct.keep (.inl (by omega)) h.space))

theorem DirectStorage.first (space : DirectStorage domain v m)
    (h : LiteralEntry domain v m body) (size : body.length ≤ 131072)
    (call : BlockCall v w u (parsed v w m (sizeField (v 14) ++ body)) ZstdPC.decode) :
    Block.FirstLayout domain u (frameRAM v (parsed v w m (sizeField (v 14) ++ body))) := by
  have layout := h.layout w size
  have := h.top
  have := h.innerTop
  have := h.fits 2
  have := h.dataAbove
  have := space.above
  have := space.room
  have := space.separate
  have := call.sp
  have := call.state
  have := call.data.trans layout.ptr
  have := call.len.trans layout.len
  have len := h.source.length
  rw [List.length_append] at len
  have bottom : Block.sp u+848 = inner v := by unfold Block.sp; omega
  have work : readLE (frameRAM v (parsed v w m (sizeField (v 14) ++ body))) 8 (u 10) = v 10 := by
    rw [call.state,frameRAM.work h.toEntry]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · refine ⟨by omega,fun i lo hi => space.stack i (by omega) (by omega),by omega,by omega,
      fun i lo hi => h.localStack i (by omega) (by omega),by omega,by omega,?_,?_,by omega,
      by omega,by omega⟩
    · rw [work]; exact space.table
    rw [work]; exact space.dest
  · refine ⟨space.rom.mapped,?_⟩
    intro i hi
    rw [parsed.below h w (by have := space.below; omega)]
    exact space.rom.bytes i hi
  · exact .inl (Nat.le_trans space.below (by omega))
  · exact .inl (Nat.le_trans space.below (by omega))
  · exact .inr (Nat.le_trans space.below (by omega))
  exact .inr (Nat.le_trans space.below (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
