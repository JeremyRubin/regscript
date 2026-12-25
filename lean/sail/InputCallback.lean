import InputAfterAuth
import InputAuthLinked
import InputAuthRun

/-! The pooled callback receives three spans. For every ABI-compliant
  reply, rebuild the saved frame and continue through the program debit. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled WalkBatch.Preflight

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w r : Registers}
  {base wire len fuel slots width stream : Nat} {ticks : UInt32}
  {program xs : List UInt8}
variable {callback user : Nat}

theorem AuthWrites.frame (same : AuthWrites base a m) : FrameWrites base a m :=
  fun k away => same k (by omega)

theorem PooledStack.limit (h : PooledStack domain base r m)
    (hit : Link.AtPC text domain s fuel (inputBase+127) w m)
    (fixed : Fixed base (args r) w)
    (auth : AuthInput domain base w m callback user wire len ticks)
    (fail : ¬ (ticks.toNat ≤ 16000000 ∧ len ≤ 16 * w 8)) :
    Rejected domain s r := by
  obtain ⟨_, _, step, live⟩ := input_auth.refuse verifier_image hit h.input fixed auth fail
  have same : AuthWrites base (authSpills m base w) m := authSpills.keep
  have zero := h.retain (a := authSpills m base w) fun k away => same k (by omega)
  exact (h.keep (fun k lo _ => same k (by omega)) zero).reject step live

theorem PooledStack.authenticate (h : PooledStack domain base r m)
    (hit : Link.AtPC text domain s fuel (inputBase+127) w m)
    (fixed : Fixed base (args r) w)
    (auth : AuthInput domain base w m callback user wire program.length ticks)
    (outside : code.length ≤ callback)
    (cap : ticks.toNat ≤ 16000000) (fits : program.length ≤ 16 * w 8)
    (output : w 16 = frame r+4) (balance : w 15 = r 15)
    (safe : r 15+4 ≤ base ∨ base+496 ≤ r 15)
    (input : StreamSource domain base m (w 12) stream xs)
    (layout : Layout domain base (w 10) wire slots width program dataAddress rodata m) :
    let a := authRAM m base w
    ThroughAuth text domain s a w inputBase callback user wire program.length
      (fun ok back => Link.ThroughFills text domain (fun cpu =>
        AfterAuth domain cpu r a base (w 10) wire slots width stream (w 11) xs program ticks ok)
        back) := by
  obtain ⟨same, fields, called⟩ := input_auth.run verifier_image hit h.input fixed auth
    outside cap fits
  have frame : PooledFrame domain base r (authRAM m base w) :=
    ⟨h.keep (fun k lo _ => same k (by omega))
      (h.retain fun k away => same k (by omega)), fields.output.trans output⟩
  apply called.map
  rintro ok back ⟨t, ret⟩
  have source : StreamSource domain base (authRAM m base w) (t 19) stream xs := by
    rw [ret.items]
    exact input.keep same.frame
  simpa only [ret.verifier] using frame.afterAuth ret.ready ret.ram ret.fixed ret.verdict ret.declared ret.arg
    ret.length fields.program fields.workspace source fields.pool auth.pool auth.mapped
    (by omega) fields.balance (layout.keep same.frame)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
