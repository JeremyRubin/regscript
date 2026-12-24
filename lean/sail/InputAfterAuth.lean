import InputDebitRun
import InputSetupRun
import InputSetupLinked

/-! From the authentication result to the public rejection or the
  first deque instruction. The host clear is required only on success. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled WalkBatch.Preflight

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w r : Registers}
  {base p wire len fuel slots width addr : Nat} {ticks : UInt32}
  {program : List UInt8} {bytes : List Nat}
variable {stream q : Nat} {ok : Bool}

theorem Layout.status (h : Layout domain base p wire slots width program addr bytes m)
    (same : FrameWrites base a m) : workspaceOK a p = workspaceOK m p := by
  have gap := h.gap
  have := h.headerSize
  unfold OutsideInput at gap
  have eq : readLE a 4 (p+4048) = readLE m 4 (p+4048) :=
    read_same _ _ fun k lo hi => same k (by omega)
  rw [workspaceOK, workspaceOK, eq]

def AfterAuth (domain : Nat → Prop) (s : Cpu) (r : Registers) (m : RAM)
    (base p wire slots width len : Nat) (program : List UInt8) (ticks : UInt32) (ok : Bool) :=
  if ok = true ∧ Compute.entry program.length ≤ ticks.toNat then
    ∃ t a, SetupWrites base a m ∧
      Funded domain s r t a base p wire slots width len 38 program ticks
  else Rejected domain s r

theorem PooledFrame.afterAuth (h : PooledFrame domain base r m)
    (ready : Ready s w (ptr (inputBase+157))) (ram : Covers s m domain)
    (fixed : Fixed base (args r) w)
    (verdict : w 10 = ok.toNat) (declared : w 9 = 0xdb) (arg : w 18 = wire)
    (size : w 21 = program.length) (programPtr : readLE m 8 (base+424) = wire)
    (workspace : readLE m 8 (base+32) = p)
    (descriptor : Mapped domain 16 (w 19)) (room : w 19+16 ≤ 2^64)
    (apart : w 19+16 ≤ base+80 ∨ base+424 ≤ w 19)
    (data : readLE m 8 (w 19) = stream) (length : readLE m 8 (w 19+8) = len)
    (pool : readLE m 8 (base+24) = q) (nonnull : q ≠ 0)
    (mapped : Mapped domain 4 q) (safe : q+4 ≤ base+64 ∨ base+424 ≤ q)
    (balance : readLE m 4 q = ticks.toNat)
    (layout : Layout domain base p wire slots width program dataAddress rodata m) :
    Link.ThroughFills text domain
      (fun back => AfterAuth domain back r m base p wire slots width len program ticks ok) s := by
  cases ok
  · have next : Link.AtPC text domain s 1 (inputBase+261) w m := by
      apply verifier_image.segment (by decide) ready ram
      have setup : SetupCode (loadLinked text 0) inputBase := input_setup
      rw [setup.auth, if_pos (show w 10 = 0 from verdict)]
      exact Link.Reaches.tail _ _ _ _
    apply Link.ThroughFills.done
    rw [AfterAuth, if_neg (by simp)]
    exact h.reject next fixed
  have setup := input_setup.run verifier_image ready ram h.input fixed (by rw [verdict]; decide)
    declared arg programPtr workspace descriptor room apart data length pool nonnull mapped safe balance
  apply setup.map
  rintro back ⟨t, a, hit, held, count, loaded, same, fields, _⟩
  have frame := h.keep (fun k _ _ away => same k away) (h.retain fun k away => same k (by omega))
  rw [size] at fields
  have step := frame.charge hit held (count.trans size) loaded fields (layout.keep same.frame)
  unfold AfterAuth
  by_cases enough : Compute.entry program.length ≤ ticks.toNat
  · rw [if_pos enough] at step
    rw [if_pos ⟨rfl, enough⟩]
    exact ⟨_, _, debitRAM.keep.trans same, step⟩
  rw [if_neg enough] at step
  rw [if_neg (fun h => enough h.2)]
  exact step

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
