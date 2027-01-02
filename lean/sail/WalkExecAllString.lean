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
    (input : ConstantEntry e policy k pos b rest s w z work calls [id])
    (code : StringCode (loadLinked e.text 0) e.start writer)
    (control : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (origin : e.addr = 0x1bca0)
    (family : b.toNat / 16 = 13) (short : 48 ≤ id.toNat ∧ id.toNat ≤ 54) :
    if work.remaining.toNat < 4 then
      FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner
    else
      ∃ a u, ReadStep e.v a z ∧ WalkCaller e.domain e.v w u e.caller e.pc a e.site e.owner ∧
        ExecutionState e.domain e.v a (e.caller 11) e.program e.dir.routines.length
          e.addr e.bytes (bodyCost work 4) calls (k.reader e.activation e.dir (pos+2) rest) e.activation.stack ∧
        u 2+112 = e.v 2 ∧
        WriteCall e s u a writer (e.start+457) (b.toNat%16) (specialPtr (id % 16))
          (specialBytes e.bytes (id % 16)) := by
  cases input with
  | literal kind => omega
  | special _ writes saved dst machine index state hit =>
    have row : (id % 16).toNat = id.toNat - 48 ∧
        (id % 16).toNat ≤ ReleaseConstantFields.lastID :=
      (show ∀ i : Fin 256, let x := UInt8.ofFin i
        48 ≤ x.toNat ∧ x.toNat ≤ 54 → (x % 16).toNat = x.toNat - 48 ∧
          (x % 16).toNat ≤ ReleaseConstantFields.lastID by decide +kernel) id.toFin short
    rw [← row.1] at index
    have next := code.balance control.finish.image hit entry machine state.budget
    split
    · rename_i low
      rw [if_pos low] at next
      exact saved.stringShort code control.effect.exit control.finish writes next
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
      link, target, dest, ptr, len.trans specialBytes.length.symm, updated.rom.string origin row.2,
      _, call⟩
    obtain ⟨_, _, ready, _⟩ := call
    exact frame.nested_fits held.args.fits (.refl _) ready

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
