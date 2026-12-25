import WalkExecMeter
import WalkExecEmptyResult

/-! When the directory consumes the available balance, every
  nonempty main range fails on the first dispatch debit. No switch
  arm or host operation runs between the fetch and INVALID. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {calls : UInt32} {b : UInt8} {bs : List UInt8}

theorem FirstExec.depleted
    (first : FirstExec text domain s v caller pc (execRAM v m p (b::bs).length) site start owner)
    (code : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (entry : DequeCaller domain v caller pc)
    (data : ExecWire domain v (execRAM v m p (b::bs).length) p (b::bs))
    (budget : ExecBudget v (execRAM v m p (b::bs).length) work calls)
    (empty : work.remaining.toNat = 0) :
    ∃ a, LocalWrites v a (execRAM v m p (b::bs).length) ∧
      AtStatus text domain s v caller pc a site owner 0 := by
  obtain ⟨fuel,w,⟨_, steps, ready, ram⟩, args, frame, call⟩ := first
  have abi := call.asCaller args entry data
  have reader := call.operand args data
  obtain ⟨meter, ptr⟩ := budget.meter (b := b) (bs := bs) entry call args abi
  have := entry.machine
  have := entry.room
  have := call.machine
  have result := debitCode.packed code.image code.push code.pop ready ram abi reader
    (by omega) (fun k lo hi => entry.mapped k (by omega) (by omega)) ptr
    (by unfold poolBase; omega) call.execute meter
  rw [Charged, if_pos empty] at result
  obtain ⟨_, t, same, value, _, run, hit, covered⟩ := result
  let a := consumed w (b::bs).length b bs (execRAM v m p (b::bs).length)
  have next : Link.AtPC text domain s (fuel+29) (site+214) t a :=
    ⟨_, steps.append run, hit, covered⟩
  have held : Restores w t := fun i _ free => same i free
  have writes : LocalWrites v a (execRAM v m p (b::bs).length) := call.consumedLocal args abi
  exact ⟨_, writes, _, _, next, args.restored held next,
    (frame.steady (.ofRestores held)).keepSpills (fun k lo _ => writes k (by omega)),
    call.toExecRegs.after held, value⟩

theorem toFirst.depleted
    (run : toFirst text domain s v caller pc m site start workspace owner storage dir)
    (code : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (small : dir.cursorBanks.length ≤ 255)
    (data : ExecWire domain v m (caller 11+dir.starts.1) dir.main)
    (safe : AwayFromWorkspace workspace slots width (caller 11+dir.starts.1) dir.main.length)
    (budget : ExecBudget v m work calls) (empty : work.remaining.toNat = 0)
    (nonempty : dir.main ≠ []) :
    Finishing text domain s v caller pc site owner false := by
  have wire := data.first (storage := storage) space small safe
  have paid := budget.first (storage := storage) (p := caller 11+dir.starts.1)
    (n := dir.main.length) entry space small
  unfold toFirst firstRAM at run
  apply run.map
  intro back first
  cases h : dir.main with
  | nil => contradiction
  | cons b bs =>
    rw [h] at first wire paid
    obtain ⟨_, _, status⟩ := FirstExec.depleted first code debitCode entry wire paid empty
    have cleanup := status.failed code.status code.image (by decide) (by decide)
    exact ⟨_, cleanup.free code.status code.exit code.image⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
