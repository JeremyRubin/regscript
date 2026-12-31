import InputWitness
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

variable {env : Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w r : Registers}
  {base wire len fuel slots width stream : Nat} {ticks : UInt32}
  {program xs : List UInt8}
variable {callback user : Nat}

variable {refs : Pointers} {n : Nat} {control : List UInt8} {annex : Option (List UInt8)}

theorem Witness.streamSource {xs : List UInt8}
    (input : Witness domain base r m refs xs.length n control annex ticks)
    (payload : StreamPayload domain m refs.stream xs)
    (stable : xs.length ≠ 0 → StableInput r base refs.stream xs.length)
    (top : base+464 = frame r) (same : FrameWrites base a (initialized m r)) :
    StreamSource domain base a (r 12) refs.stream xs := by
  have := input.extra.count
  have := input.arraySafe.stack
  refine ⟨(input.keep top same).first, by omega,
    payload.keep (fun k lo hi => (stable (by omega)).keep top same k lo hi), ?_⟩
  intro live
  have := (stable live).stack
  omega

theorem Layout.programSpan {p slots width wire addr : Nat} {program : List UInt8}
    {bytes : List Nat} (h : Layout domain base env p wire slots width program addr bytes m) :
    AuthSpan domain base wire program.length program m := by
  have gap := h.wireSafe
  unfold OutsideInput at gap
  exact ⟨rfl, h.mapped, Nat.le_of_lt h.endPtr, by omega, h.byte⟩

theorem AuthWrites.frame (same : AuthWrites base a m) : FrameWrites base a m :=
  fun k away => same k (by omega)

theorem PooledStack.limit (h : PooledStack domain base r m)
    (hit : Link.AtPC text domain s fuel (inputBase+115) w m)
    (fixed : Fixed base (args r) w)
    (auth : AuthInput domain base w m callback user wire len ticks)
    (fail : ¬ (ticks.toNat ≤ 16000000 ∧ len ≤ 16 * w 29)) :
    Rejected domain s r := by
  obtain ⟨_, _, a, step, live, same⟩ := input_auth.refuse verifier_image hit h.input fixed auth fail
  have zero := h.retain (a := a) fun k away => same k (by omega)
  exact (h.keep (fun k lo _ => same k (by omega)) zero).reject step live

theorem PooledStack.authenticate (h : PooledStack domain base r m)
    (hit : Link.AtPC text domain s fuel (inputBase+115) w m)
    (fixed : Fixed base (args r) w)
    (auth : AuthInput domain base w m callback user wire program.length ticks)
    (outside : code.length ≤ callback)
    (cap : ticks.toNat ≤ 16000000) (fits : program.length ≤ 16 * w 29)
    (output : w 16 = frame r+4) (balance : w 15 = r 15)
    (safe : r 15+4 ≤ base ∨ base+464 ≤ r 15)
    (input : StreamSource domain base m (w 12) stream xs)
    (layout : Layout domain base (w 11) (w 10) wire slots width program dataAddress rodata m) :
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
  exact frame.afterAuth ret.ready ret.ram ret.fixed ret.verdict ret.arg fields.items
    fields.savedLength fields.verifier fields.program fields.workspace (input.keep same.frame)
    fields.pool auth.pool auth.mapped (by omega) fields.balance (layout.keep same.frame)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
