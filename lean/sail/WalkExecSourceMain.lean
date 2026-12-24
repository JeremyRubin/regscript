import WalkExecBankFinish

/-! Discharge main-entry source obligations from the deque
  caller, the scan and the backing decision. Read both ordinal bytes
  from the original machine before the stack is installed. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

variable {domain : Nat → Prop} {v t caller : Registers} {m a : RAM}
  {pc id storage size used lengths out workspace slots width cost : Nat}
  {b : ReleaseDirectory.Bank} {banks : List ReleaseDirectory.Bank}
  {bank : ReleaseMachine.Bank} {dir : ReleaseControl.Directory} {program : List UInt8}

open SourceOp ReleaseInterpreter
variable {p n count site start addr owner : Nat} {s : Cpu}
  {text bytes : List Nat} {contents : RAM} {zero : Bool} {calls : UInt32}
  {work : CSource.Charge.Work}
variable {ok : Bool} {length pos : Nat}

open CSource.Charge

theorem MainEntry.finishSources
    (run : MainEntry text domain s v caller pc m site start program addr bytes workspace slots width work)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width) (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length addr bytes.length)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (base : readLE m 8 (v 10+80) = caller 11) (stream : StreamCounters v m length pos)
    (outer : readLE m 1 (v 10+72) = 0) (inactive : readLE m 1 (v 10+73) = 0)
    (execute : ∀ calls, SourceExecution text domain v caller pc site start program dir addr bytes
      (bodyCost work cost) calls workspace width length pos ok) :
    ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
      FinishedPaths text domain s v caller pc a site workspace slots width dir
        (fun p => FreshSources domain v p dir (caller 11) program.length addr bytes.length
          workspace slots width) ok := by
  let c := readLE m 4 (v 10+24)
  have initial : c = c.toUInt32.toNat := (UInt32.toNat_ofNat_of_lt' (read_fits m 4 _)).symm
  obtain ⟨a, writes, data, _, launch⟩ := run.launch input space apart decision parsed initial base
  have empty := EmptyRegisters.afterScan input space header writes data.masksClear
  have small := (NanoBase.DirectorySpans.facts parsed).cursors
  have ready := launch.registers input.toDequeCaller space small empty
  have stable (n : Nat) (lo : 72 ≤ n) (hi : n ≤ 73) :
      readLE (clearLengths a workspace) 1 (v 10+n) = readLE m 1 (v 10+n) := by
    have := input.top
    have := input.high
    have := input.machine
    apply read_same
    intro k x y
    rw [clearLengths.machine space k (by omega) (by omega), writes k (by omega), arenaReference,
      preflightRAM.keep (by omega), input.keepMachine (by omega) (by omega)]
  exact ⟨a, writes, ready.finishSources input.toDequeCaller space parsed data.storage
    (stream.scanned input.toDequeCaller writes space) ((stable 72 (by decide) (by decide)).trans outer)
    ((stable 73 (by decide) (by decide)).trans inactive) (execute _)⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
