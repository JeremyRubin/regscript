import ZstdAfterBlock
import ZstdBlockRun

/-! Lift compressed_block rejections through both outer decoder frames.
  An input containing only one block byte always fails. Even a raw
  section with no literals still needs the sequence count. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {w t u v : Registers} {m a : RAM}
  {fuel pc : Nat} {tag b : Byte}

theorem rejectedDirect (h : DirectEntry domain v) (link : v 1 = address pc)
    (args : Arguments v w ZstdPC.raw) (frame : ReturnFrame v w m (frameRAM v a))
    (call : BlockCall v w u a ZstdPC.decode)
    (bad : Rejected domain s fuel (ZstdPC.decode+119) u (frameRAM v a)) :
    ∃ r z, Preserved v r ∧ r 10 = 0 ∧ Link.AtPC text domain s (fuel+105) pc r z := by
  obtain ⟨t, z, same, status, outside, back⟩ := bad
  have hold : ∀ i, live v i → z i = frameRAM v a i := by
    have := h.innerTop
    intro i liveByte
    unfold live at liveByte
    exact outside i (.inr (by rw [call.sp]; omega))
  obtain ⟨r, intact, result, done⟩ := zstdAfterBlock h link args frame call same hold back
  rw [blockResult, if_pos status] at result
  exact ⟨r, z, intact, result, done⟩

theorem single (hit : Link.AtPC text domain s fuel ZstdPC.block u a) (input : Input domain u)
    (link : u 1 = address pc) (one : u 12 = 1) : Rejected domain s fuel pc u a := by
  by_cases raw : kind (byte u a) ≤ 1
  · have bound : 1 ≤ width u a := (plainWidth.bounds _).1
    exact zstdBlockOverrun hit input link raw (.inr (by unfold used; omega))
  apply zstdBlockTruncated hit input link
  rw [headerBytes, if_pos (by omega), codedWidth]
  split <;> omega

private theorem prefixSize (h : DirectEntry domain v) (data : v 11 ≠ 0)
    (short : tag.toNat < 253) (eq : v 14 = tag.toNat) :
    prefixResult (v 11) [tag, b] = v 14 := by
  have nz : tag.toNat ≠ 0 := eq ▸ h.size
  have noTape : RestrictedC.prefixProgram.tapeBits tag.toNat Zstd.Native.slots Zstd.Native.page = 0 := by
    change (if 131072 < tag.toNat then _ else 0) = _
    rw [if_neg (by omega)]
  have cap : tag.toNat ≤ Zstd.Native.maximum := by change tag.toNat ≤ 4000000; omega
  have resident : tag.toNat ≤ Zstd.Native.slots * Zstd.Native.page := by change tag.toNat ≤ 131072; omega
  have len : [tag,b].length < Zstd.Native.maximum := by change 2 < 4000000; decide
  have parsed : Zstd.Native.prefixLength [tag,b] = some (tag.toNat, [b]) := by
    simp [Zstd.Native.prefixLength, RestrictedC.prefixProgram, guard, short,
      show tag.toNat ≠ 255 by omega]
  rw [prefixResult, if_neg data, Zstd.Native.readPrefix, guard, if_pos len, parsed, eq]
  change RVPrefix.value (Zstd.Native.finishPrefix tag.toNat [b]) = _
  simp [Zstd.Native.finishPrefix, RVPrefix.value, noTape, cap, nz, resident,
    RestrictedC.PrefixProgram.tapeBytes, show RestrictedC.prefixProgram.byteBits = 8 by rfl,
    guard, show 1 ≤ tag.toNat by omega]

private theorem singleInput (h : DirectEntry domain v) (data : v 11 ≠ 0)
    (short : tag.toNat < 253) (eq : v 14 = tag.toNat)
    (source : Source domain v m [tag, b]) :
    let z := parsed v w m [tag,b]
    readLE z 8 (inner v+136) = v 11+1 ∧ readLE z 8 (inner v+144) = 1 := by
  have := h.innerTop
  have := h.size
  have fits : v 11+2 < 2^64 := source.fits
  let p := inner v+136
  let tape := stack v+24
  let ptr := storeLE (setup v w m) 8 p (v 11+1)
  let len := storeLE ptr 8 (p+8) 1
  have events : parsed v w m [tag,b] = storeLE len 8 tape 0 := by
    rw [parsed, RVPrefix.events.eq_def, if_neg data, if_neg (by change ¬2 ≥ 4000000; decide)]
    dsimp only
    rw [RVPrefix.tagEvents, if_neg (by omega), if_pos short]
    rfl
  dsimp only
  rw [events]
  constructor
  · refine Eq.trans (read_same (other := ptr) _ _ ?_) (read_store _ _ _ _ (by omega))
    intro i lo hi
    unfold tape len p
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  refine Eq.trans (read_same (other := len) _ _ ?_) (read_store _ _ _ _ (by decide))
  intro i lo hi
  unfold tape
  exact store_outside _ _ _ _ _ (by omega)

theorem zstdSingleBlockByte (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : DirectEntry domain v) (source : Source domain v m [tag,b])
    (data : v 11 ≠ 0) (short : tag.toNat < 253) (eq : v 14 = tag.toNat)
    (room : 848 ≤ inner v) (mapped : Mapped domain 848 (inner v-848))
    (away : v 2 ≤ v 11 ∨ v 11+2 ≤ inner v-848) :
    Link.ThroughFills text domain (fun back =>
      ∃ r z, Preserved v r ∧ r 10 = 0 ∧ Link.AtPC text domain back 243 pc r z) s := by
  apply (zstdToBlock entry ram h source (prefixSize h data short eq)).map
  rintro back ⟨w, u, args, frame, call, hit⟩
  obtain ⟨ptr, one⟩ := singleInput (w := w) h data short eq source
  have size := call.len.trans one
  have base := call.data.trans ptr
  have fixed : ∀ i, u i < 2^64 := by
    obtain ⟨_, _, ready, _⟩ := hit
    intro i
    by_cases physical : 0 < i ∧ i < 32
    · obtain ⟨word, val, _⟩ := ready.gprs ⟨i-1, by omega⟩
      change word.toNat = u (i-1+1) at val
      rw [Nat.sub_add_cancel physical.1] at val
      rw [← val]; exact word.isLt
    rw [call.fixed i (by simp [volatile]; omega) (by omega) (by simp [decodeSlots]; omega)]
    exact frame.fits i
  have input : Input domain u := by
    have := h.top
    have := h.innerTop
    have fits : v 11+2 < 2^64 := source.fits
    refine ⟨⟨fixed, by rw [call.sp]; exact room, by unfold sp; rw [call.sp]; exact mapped⟩,
      by omega, ?_, ?_⟩
    · intro i lo hi
      exact source.mapped i (by omega) (by change i < v 11+2; omega)
    unfold sp
    rw [call.sp]
    omega
  exact rejectedDirect h link args frame call (single hit input call.link size)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
