import WalkExecAllConstant
import WalkExecAllWriteCall
import WalkExecStringReturn

/-! For an assigned string ID, follow the four-unit debit through
  cleanup on exhaustion or to the linked write of the 32-byte entry. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge ReleaseBatch

variable {e : Main} {policy pos writer take reader : Nat} {l : BatchId.Site}
  {k : Scope} {b id : UInt8} {rest : Bytes} {s : Cpu} {w : Registers}
  {z : RAM} {work : Work} {calls : UInt32}

theorem ConstantEntry.string
    (input : ConstantEntry e policy k pos b rest s w z work calls [255,id])
    (constant : ConstantCode e.text e.start policy)
    (code : StringCode (loadLinked e.text 0) e.start writer)
    (control : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (origin : e.addr = 0x19188) :
    if work.remaining.toNat < 4 then
      FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner
    else
      ∃ a u, ReadStep e.v a z ∧ WalkCaller e.domain e.v w u e.caller e.pc a e.site e.owner ∧
        ExecutionState e.domain e.v a (e.caller 11) e.program e.dir.routines.length
          e.addr e.bytes (bodyCost work 4) calls (k.reader e.activation e.dir (pos+3) rest) e.activation.stack ∧
        u 2+112 = e.v 2 ∧
        WriteCall e s u a writer (e.start+350) (b.toNat%16) (specialPtr id)
          (specialBytes e.bytes id) := by
  cases input with
  | literal plain => exact (plain rfl).elim
  | special valid writes saved dst machine index state hit =>
    have next := code.balance control.finish.image hit entry machine state.budget
    split
    · rename_i low
      rw [if_pos low] at next
      exact saved.stringShort constant control.effect.exit control.finish writes next
    rename_i enough
    rw [if_neg enough] at next
    have call := code.funded control.finish.image next entry machine state.budget (Nat.le_of_not_gt enough)
    obtain ⟨changed, spills, updated⟩ := state.stringReceipt entry writes
    have held := saved.keep spills
    have frame := stringRegs.frame (start := e.start) (work := work) held.inner
    obtain ⟨link, target, dest, ptr, len⟩ := stringRegs.fields (start := e.start) (work := work)
      dst machine (entry.machine ▸ entry.fits 10) index
    refine ⟨_, _, changed, ⟨held.args, held.call, held.outer, frame⟩, updated,
      frame.top.trans held.args.sp, ?_,
      link, target, dest, ptr, len.trans specialBytes.length.symm, updated.rom.string origin valid,
      _, call⟩
    obtain ⟨_, _, ready, _⟩ := call
    exact frame.nested_fits held.args.fits (.refl _) ready

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
