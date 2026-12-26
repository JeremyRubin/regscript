import InputPrefixRun
import InputPrefixCall
import RegScript.RV.Verifier.PooledEntry
import Link.Spills

/-! Enter verify_input from rs_verify_pooled with either caller output
  choice. The shared verifier always receives the non-null local receipt.
  Stop at its own stack push, preserving the pooled wrapper's saved words. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier.Pooled

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {r w t : Registers} {start fuel len stream wire bytes callback : Nat}

private theorem pushFrame (code : PooledPrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (ready : Ready s r (ptr 5)) (ram : Covers s m domain)
    (call : Call r) :
    Link.AtPC text domain s 5 10 (pushed r) (applyStores (Spill.saves r (frame r) saved) m) := by
  have := call.room
  have := call.stack
  have := call.output
  have sub : rv.plus (r 2) (2^64-48) = frame r := by
    change (r 2+(2^64-48))%2^64 = r 2-48
    omega
  apply image.segment (by decide) ready ram
  rw [code.push]
  dsimp only
  rw [sub, show rv.plus (r 16) 0 = r 16 from Nat.mod_eq_of_lt (by omega)]
  have enough : frame r+48 ≤ 2^64 := by rw [call.toCaller.top]; omega
  exact Link.Reaches.save enough (by decide) (Link.Reaches.tail _ _ _ _)

private theorem beforeCall (code : PooledPrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (ready : Ready s r (ptr 5)) (ram : Covers s m domain)
    (call : Call r) :
    ∃ n, Link.AtPC text domain s n 16 (pushed r) (Verifier.Pooled.start m r) := by
  have pushedFrame := pushFrame code image ready ram call
  have branch := code.output rv (pushed r)
  rw [show pushed r 16 = r 16 from rfl] at branch
  by_cases missing : r 16 = 0
  · rw [if_pos missing] at branch
    rw [Verifier.Pooled.start, Verifier.clearReceipt, if_pos missing]
    exact ⟨_, pushedFrame.then_tail image (by decide) branch⟩
  rw [if_neg missing] at branch
  have first := pushedFrame.then_tail image (by decide) branch
  refine ⟨11, ?_⟩
  apply first.then_segment image (k := 5) (by decide)
  rw [code.clear, show pushed r 8 = r 16 from rfl]
  exact clearTrace.run missing call.output

theorem PooledPrefixCode.enter (code : PooledPrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (ready : Ready s r (ptr 5)) (ram : Covers s m domain)
    (call : Call r) :
    ∃ n, Link.AtPC text domain s n start (args r) (Verifier.Pooled.start m r) := by
  obtain ⟨_, first⟩ := beforeCall code image ready ram call
  have branch := code.balance rv (pushed r)
  rw [if_neg (show pushed r 15 ≠ 0 from call.provided)] at branch
  have next := first.then_tail image (by decide) branch
  have setup := code.setup rv (pushed r)
  have := call.stack
  have := call.toCaller.top
  have dest : rv.plus (pushed r 2) 4 = frame r+4 := Nat.mod_eq_of_lt (by
    change frame r+4 < 2^64
    omega)
  rw [dest, show rv.plus (pushed r 15) 0 = r 15 from Nat.mod_eq_of_lt call.balance] at setup
  have entry := next.then_tail image (by decide) setup
  exact ⟨_, entry.then_tail image (by decide) (Replay.direct_call code.call _)⟩

theorem PooledPrefixCode.run (code : PooledPrefixCode (loadLinked text 0) start)
    (body : PrefixCode (loadLinked text 0) start) (image : Link.Image text)
    (ready : Ready s r (ptr 5)) (ram : Covers s m domain)
    (call : Call r)
    (inputs : PrefixInput domain (initialized m r) (args r) stream len wire bytes callback) :
    ∃ fuel w, Link.AtPC text domain s fuel (start+47) w (initialized m r) ∧
      PrefixRegs (args r) w len callback ∧ consistent (restoreReads r) (initialized m r) := by
  obtain ⟨_, _, steps, entry, covered⟩ := code.enter image ready ram call
  have output : args r 16 ≠ 0 := by change frame r+4 ≠ 0; omega
  obtain ⟨_, w, ⟨t, more, result⟩, saved⟩ :=
    body.run image entry covered call.inputs output call.provided inputs
  exact ⟨_, w, ⟨t, steps.append more, result⟩, saved, call.stack_saved m⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
