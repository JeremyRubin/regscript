import VerifierFetch
import Zstd.Sequence.CopyDispatchFill
import Zstd.Sequence.CopyDispatchVerifier

/-! Resident literal runs start at +1214. Raw runs choose an inline
    store or memcpy. Repeated runs call memset, returning at +1234.
    The empty case reaches match copying without a literal access. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {fuel base pos n src : Nat}

theorem zstdDispatchZero (hit : Link.AtPC text domain s fuel (ZstdPC.block+1214) w m)
    (h : CopyDispatchInput domain w m base pos 0) :
    ∃ r, r 10 = 0 ∧ r 12 = base+pos ∧ (∀ i, i ∉ [10,12] → r i = w i) ∧
      Link.AtPC text domain s (fuel+8) (ZstdPC.block+1368) r (copyCountRAM m (w 2) 0) := by
  obtain ⟨len,dst,keep⟩ := h.values
  rw [Nat.zero_mul] at len
  exact ⟨_,len,dst,keep,zstd_sequence_copy_dispatch.beginRun verifier_image hit h⟩

theorem zstdDispatchRaw (hit : Link.AtPC text domain s fuel (ZstdPC.block+1214) w m)
    (h : CopyDispatchInput domain w m base pos n) (live : n ≠ 0)
    (kind : readLE m 4 (w 2+104) = 0) (source : readLE m 8 (w 2+96) = src) :
    ∃ r, r 10 = 1 ∧ r 12 = base+pos ∧ r 19 = src ∧
      (∀ i, i ∉ [10,12,19] → r i = w i) ∧
      Link.AtPC text domain s (fuel+14) (if n ≠ 1 then ZstdPC.block+1355 else ZstdPC.block+1238)
        r (copyDispatchRAM m (w 2) n (base+pos)) :=
  zstd_sequence_copy_dispatch.rawRun verifier_image hit h live kind source

theorem zstdDispatchRLE (hit : Link.AtPC text domain s fuel (ZstdPC.block+1214) w m)
    (h : CopyDispatchInput domain w m base pos n) (live : n ≠ 0)
    (kind : readLE m 4 (w 2+104) = 1) (source : readLE m 8 (w 2+96) = src)
    (byte : Mapped domain 1 src) (away : src < w 2+24 ∨ w 2+40 ≤ src)
    (room : base+pos+n ≤ 2^64) (output : Mapped domain n (base+pos)) :
    ∃ r, Link.FillCall domain r (ZstdPC.block+1234) ∧ r 10 = base+pos ∧
      r 11 = (m src).toNat ∧ r 12 = n ∧ (∀ i, i ∉ [1,10,11,12] → r i = w i) ∧
      Link.AtPC text domain s (fuel+20) 49153 r (copyDispatchRAM m (w 2) n (base+pos)) :=
  zstd_sequence_copy_dispatch.fillRun verifier_image hit h live kind source byte away room output

theorem zstdDispatchResume (hit : Link.AtPC text domain s fuel (ZstdPC.block+1234) w m) :
    Link.AtPC text domain s (fuel+1) (ZstdPC.block+1365) w m :=
  hit.then_tail verifier_image (by decide) (zstd_sequence_copy_dispatch.resume rv w)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
