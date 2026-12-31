import ZstdTableEntry
import ZstdTableVerifier
import ZstdSequenceRun
import ZstdBlockDirect

/-! The first sequence table cannot reuse prior state in a direct
  decoder invocation. The initialization of recent[2] also clears the
  adjacent have_sequences byte in the linked image. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {w t v : Registers} {m a : RAM} {fuel pc : Nat}

theorem zstdFirstReuse (hit : Link.AtPC text domain s fuel ZstdPC.table t (tableRAM w m))
    (input : Input domain w) (link : w 1 = address pc) (call : FirstTable w m t ZstdPC.block)
    (mode : modeByte w m/64 = 3) (above : w 2 ≤ w 10) (bound : w 10+36 < 2^64)
    (mapped : Mapped domain 1 (w 10+36)) (empty : readLE m 1 (w 10+36) = 0) :
    Rejected domain s fuel pc w m := by
  have flag : readLE (tableRAM w m) 1 (t 10+36) = 0 := by
    rw [call.state]
    exact (read_same _ _ (fun i lo hi =>
      (tableRAM.scratch w m).outside input.space i (.inr (by omega)))).trans empty
  obtain ⟨u, kept, result, done⟩ := zstd_sequence_table.repeatTable verifier_image hit call.link
    (call.mode.trans mode) (by rw [call.state]; exact bound) (by rw [call.state]; exact mapped)
  rw [flag, Nat.zero_mod] at result
  have fail := zstdBlockAfterFirstTable input link call kept (fun _ _ _ => rfl) done
  rw [if_pos result] at fail
  obtain ⟨r, same, status, returned⟩ := fail
  have full := returned.weaken 48
  rw [show 48+(fuel+10+18) = fuel+76 by omega] at full
  exact ⟨_, _, same, status, (tableRAM.scratch w m).outside input.space, full⟩

theorem noPreviousTable (v : Registers) (a : RAM) :
    readLE (frameRAM v a) 1 (inner v+96+36) = 0 := by
  rw [readLE, frameRAM]
  repeat rw [store_outside _ _ _ _ _ (by omega)]
  unfold recent
  rw [storeLE, storeLE, storeLE, storeLE, storeLE]
  simp [readLE]

theorem directReuse {r : Registers} (h : DirectEntry domain v)
    (block : BlockCall v r w a ZstdPC.decode) (input : Input domain w)
    (hit : Link.AtPC text domain s fuel ZstdPC.table t (tableRAM w (frameRAM v a)))
    (call : FirstTable w (frameRAM v a) t ZstdPC.block) (mode : modeByte w (frameRAM v a)/64 = 3) :
    Rejected domain s fuel (ZstdPC.decode+119) w (frameRAM v a) := by
  have := h.innerTop
  have := h.top
  have := h.fits 2
  apply zstdFirstReuse hit input block.link call mode
  · rw [block.sp, block.state]; omega
  · rw [block.state]; omega
  · rw [block.state]
    exact fun i lo hi => h.localStack i (by omega) (by omega)
  rw [block.state]
  exact noPreviousTable _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
