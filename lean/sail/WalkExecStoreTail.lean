import WalkExecStoreResult
import WalkExecSourceRange

/-! Compose a sequence of MOVEs and the rest of the main. Account
  for the accumulated work and dispatches in the result words. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {v w t u caller : Registers}
  {text bytes : List Nat} {pc site start addr policy workspace width slots owner count index src : Nat}
  {program bs : List UInt8} {b sel : UInt8} {file : Register → Bytes}
  {cur : Suspended} {fs : List Suspended} {work next : Work} {calls : UInt32}
  {origin size romSize k : Nat}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {l : Site}
  {byte operand source writer cell take reader : Nat}
open SourceOp ReleaseInterpreter
variable {dir : ReleaseControl.Directory} {stream : List UInt8} {cost fee ticks length pos : Nat}
  {initial : RAM} {answer : Option ReleaseMachine.State}
  {host : ReleaseMachine.Host} {services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State}

theorem ResultWords.registers {v : Registers} {m a : RAM} {st : ReleaseMachine.State}
    (words : ResultWords v m work st a) (file : Register → Bytes) :
    ResultWords v m work {st with registers := file} a :=
  ⟨words.spent, words.remaining, words.dispatched, words.hashCalls, words.hashBlocks⟩

theorem MeteredRange.afterAssigns {price n : Nat}
    (ops : MeteredRange (Tests.sources file (initialBanks dir.banks)) [] 0 bs cost ticks)
    (before : AtRange text domain s v caller pc site start owner program count addr bytes
      cur [] [] [] m (bodyCost (bodyCost work fee) price) ((readLE initial 4 (v 10+24)).toUInt32+n.toUInt32))
    (head : cur.rest program = bs)
    (entry : DequeCaller domain v caller pc)
    (code : ControlCode text bytes addr site start l policy take reader)
    (linked : BranchCode text bytes addr start reader) (blocks : VerifyBlocks text bytes addr policy)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (reads : OperandReads text domain v m file (initialBanks dir.banks))
    (idle : Inactive v m []) (counters : StreamCounters v m length pos)
    (enough : fee ≤ work.remaining.toNat) (paid : price ≤ (bodyCost work fee).remaining.toNat)
    (hash : ∀ k, v 10+28 ≤ k → k < v 10+36 → m k = initial k)
    (kept : CallerBytes v workspace width owner size initial m) (stream : List UInt8) :
    ResultAtFree text domain s v caller pc site owner workspace width size initial work
      (if price+cost ≤ (bodyCost work fee).remaining.toNat ∧ pos = length then
        some {meteredState dir stream work fee (price+cost) (n+ticks) with
          registers := file}
      else none) := by
  obtain ⟨z, done, same, receipt⟩ := ops.finish before head entry code linked space
    (RangeInputs.sources entry blocks reads) (fun _ => idle) counters
  have preserve : CallerBytes v workspace width owner size initial z := by
    intro k byte other
    have := byte.machine
    have := byte.stack
    exact (same k (by omega) (by omega)).trans (kept k byte other)
  have enoughTail : cost ≤ (bodyCost (bodyCost work fee) price).remaining.toNat ↔
      price+cost ≤ (bodyCost work fee).remaining.toNat := by
    rw [bodyCost.remaining paid]
    omega
  simp only [enoughTail] at done
  split
  · rename_i success
    refine ⟨z, by simpa [success] using done, preserve, ?_⟩
    intro st eq
    cases eq
    have budget := receipt (enoughTail.mpr success.1)
    rw [bodyCost.add (bodyCost work fee) price cost, UInt32.add_assoc] at budget
    have := entry.top
    have := entry.high
    have := entry.machine
    apply ResultWords.registers
    apply ResultWords.metered enough success.1
    · rw [show (n+ticks).toUInt32 = n.toUInt32+ticks.toUInt32 from UInt32.ofNat_add _ _]
      exact budget
    exact fun k lo hi => (same k (by omega) (.inr (.inl ⟨lo, hi⟩))).trans (hash k lo hi)
  rename_i fail
  exact ⟨z, by simpa [fail] using done, preserve, by simp⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
