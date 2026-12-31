import VerifierFetch
import Zstd.Sequence.CallsState
import Zstd.Sequence.CallsVerifier

/-! From the first successful table return to the two remaining calls
    in compressed_block. Each return tests a0 before any further load. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {s : Cpu} {u t v : Registers} {m a : RAM}
  {fuel work mp count room mode b : Nat}

theorem zstdOffsetCall {n offset : Nat} (hit : Link.AtPC text domain s fuel (ZstdPC.block+166) v a)
    (input : Input domain u) (call : Sequences.TableCall u t m (u 11+offset) n count mode ZstdPC.block)
    (same : Preserved t v)
    (present : offset < u 12)
    (byte : readLE a 1 (u 11+offset) = b)
    (bound : readLE m 8 (u 10)+2048 < 2^64) :
    ∃ r, NextCall u r (readLE m 8 (u 10)) (u 11+offset)
        count (u 14-n) 1 (b/16%4) (ZstdPC.block+177) ∧
      Link.AtPC text domain s (fuel+11) ZstdPC.table r a := by
  have := input.range
  have mapped : Mapped domain 1 (u 11+offset) :=
    fun i lo hi => input.source i (by omega) (by omega)
  have addr : rv.plus (v 20) 0 = u 11+offset := by
    rw [same 20 rfl,call.modes]
    exact Nat.mod_eq_of_lt (by omega)
  have setup : Link.AtPC text domain s (fuel+9) (ZstdPC.block+175) (offsetArgs rv v b) a := by
    apply hit.then_segment verifier_image (by decide)
    change Link.Reaches domain (runSegment code rv 9 (ZstdPC.block+166) v) a _
    rw [zstd_table_calls.offsets,addr]
    exact Link.Reaches.load mapped byte (Link.Reaches.tail _ _ _ _)
  have run := setup.then_tail verifier_image (by decide) (Replay.direct_call zstd_table_calls.offsetCall _)
  exact ⟨_,NextCall.offset input call same bound,run⟩

theorem zstdAfterOffset (hit : Link.AtPC text domain s fuel (ZstdPC.block+177) v a) :
    if v 10 = 0 then Link.AtPC text domain s (fuel+1) (ZstdPC.block+502) v a
    else Link.AtPC text domain s (fuel+1) (ZstdPC.block+178) v a := by
  have test := zstd_table_calls.offsetResult rv v
  split
  · rw [if_pos (by assumption)] at test
    exact hit.then_tail verifier_image (by decide) test
  rw [if_neg (by assumption)] at test
  exact hit.then_tail verifier_image (by decide) test

theorem zstdMatchCall (hit : Link.AtPC text domain s fuel (ZstdPC.block+178) v a)
    (input : Input domain u) (call : NextCall u t work mp count room 1 mode (ZstdPC.block+177))
    (same : Preserved t v) (mapped : Mapped domain 1 mp) (fits : mp < 2^64)
    (byte : readLE a 1 mp = b) (bound : work+3072 < 2^64) :
    ∃ r, NextCall u r work mp count room 2 (b/4%4) (ZstdPC.block+188) ∧
      Link.AtPC text domain s (fuel+10) ZstdPC.table r a := by
  have addr : rv.plus (v 20) 0 = mp := by
    rw [same 20 rfl,call.modes]
    exact Nat.mod_eq_of_lt fits
  have setup : Link.AtPC text domain s (fuel+8) (ZstdPC.block+186) (matchArgs rv v b) a := by
    apply hit.then_segment verifier_image (by decide)
    change Link.Reaches domain (runSegment code rv 8 (ZstdPC.block+178) v) a _
    rw [zstd_table_calls.matchLengths,addr]
    exact Link.Reaches.load mapped byte (Link.Reaches.tail _ _ _ _)
  have run := setup.then_tail verifier_image (by decide) (Replay.direct_call zstd_table_calls.matchCall _)
  exact ⟨_,NextCall.matchLength input call same bound,run⟩

theorem zstdAfterMatch (hit : Link.AtPC text domain s fuel (ZstdPC.block+188) v a) :
    if v 10 = 0 then Link.AtPC text domain s (fuel+1) (ZstdPC.block+502) v a
    else Link.AtPC text domain s (fuel+1) (ZstdPC.block+189) v a := by
  have test := zstd_table_calls.matchResult rv v
  split
  · rw [if_pos (by assumption)] at test
    exact hit.then_tail verifier_image (by decide) test
  rw [if_neg (by assumption)] at test
  exact hit.then_tail verifier_image (by decide) test

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
