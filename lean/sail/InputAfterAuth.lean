import InputStreamEntry

/-! From the authentication result to the public rejection or the
  first deque instruction. Only success requires the memset call. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled WalkBatch.Preflight

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w r : Registers}
  {base p wire slots width addr : Nat} {ticks : UInt32}
  {program xs : List UInt8} {bytes : List Nat}
variable {stream q slot env : Nat} {ok : Bool}

theorem Layout.status (h : Layout domain base env p wire slots width program addr bytes m)
    (same : FrameWrites base a m) : workspaceOK a p = workspaceOK m p := by
  have gap := h.gap
  have := h.headerSize
  unfold OutsideInput at gap
  have eq : readLE a 4 (p+3068) = readLE m 4 (p+3068) :=
    read_same _ _ fun k lo hi => same k (by omega)
  rw [workspaceOK, workspaceOK, eq]

def AfterAuth (domain : Nat → Prop) (s : Cpu) (r : Registers) (m : RAM)
    (base p wire slots width stream env : Nat) (xs program : List UInt8) (ticks : UInt32) (ok : Bool) :=
  if ok = true ∧ Compute.entry program.length ≤ ticks.toNat then
    ∃ t a, SetupWrites base a m ∧
      Funded domain s r t a base p wire slots width xs.length 37 program ticks ∧
      StreamView domain (dequeView t) a stream xs.length 0 xs ∧
      ServiceFields domain (dequeView t) a env
  else Rejected domain s r

theorem PooledFrame.afterAuth (h : PooledFrame domain base r m)
    (ready : Ready s w (ptr (inputBase+140))) (ram : Covers s m domain)
    (fixed : Fixed base (args r) w)
    (verdict : w 10 = ok.toNat) (arg : w 8 = wire)
    (item : readLE m 8 (base+32) = slot) (size : readLE m 8 (base+24) = program.length)
    (context : readLE m 8 (base+8) = env) (programPtr : readLE m 8 (base+432) = wire)
    (workspace : readLE m 8 (base+48) = p)
    (input : StreamSource domain base m slot stream xs)
    (pool : readLE m 8 (base+40) = q) (nonnull : q ≠ 0)
    (mapped : Mapped domain 4 q) (safe : q+4 ≤ base+80 ∨ base+432 ≤ q)
    (balance : readLE m 4 q = ticks.toNat)
    (layout : Layout domain base env p wire slots width program dataAddress rodata m) :
    Link.ThroughFills text domain
      (fun back => AfterAuth domain back r m base p wire slots width stream env xs program ticks ok)
      s := by
  cases ok
  · have next : Link.AtPC text domain s 1 (inputBase+193) w m := by
      apply verifier_image.segment (by decide) ready ram
      have setup : SetupCode (loadLinked text 0) inputBase := input_setup
      rw [setup.auth, if_pos (show w 10 = 0 from verdict)]
      exact Link.Reaches.tail _ _ _ _
    apply Link.ThroughFills.done
    rw [AfterAuth, if_neg (by simp)]
    exact h.reject next fixed
  simpa only [AfterAuth, true_and] using
    h.streamEntry ready ram fixed (by rw [verdict]; decide) arg item size context programPtr
      workspace input pool nonnull mapped safe balance layout

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
