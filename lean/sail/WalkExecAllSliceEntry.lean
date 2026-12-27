import ExecSliceEntry
import WalkExecAllBaseBodies
import WalkExecAllBank
import WalkExecAllSliceModel

/-! The short form tail-calls rs_packed_slice from the base switch.
  Both extended forms call it from the packed policy switch. Record
  the distinct return paths before executing the shared body. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc off start : Nat}
  {b kind : UInt8} {f : ReleaseSliceFields.Fields} {form : ReleaseSliceFields.Form}
  {work : Work} {calls : UInt32} {args raw rest xs : Bytes}
  {policy byte operand source writer cell product slice bank take reader : Nat}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

structure SliceCaller (e : Main) (t : Registers) (pc : Nat) (b : UInt8) (m : RAM) : Prop where
  sp : t 2+112 = e.v 2
  machine : t 10 = e.v 10
  reader : t 11 = e.v 2+10088
  dst : t 13 = b.toNat%16
  status : ∀ {s r ok}, WalkSpills e.v r m → PolicyOp.Answer e.text e.domain s t pc r ok →
    AtStatus e.text e.domain s e.v e.caller e.pc r e.site e.owner (stepStatus ok.toNat)

theorem SliceCaller.keep (caller : SliceCaller e t pc b m) (same : WalkSpills e.v a m) :
    SliceCaller e t pc b a :=
  ⟨caller.sp, caller.machine, caller.reader, caller.dst,
    fun more => caller.status (fun i h => (more i h).trans (same i h))⟩

structure SliceEntry (e : Main) (k : Scope) (pos : Nat) (b : UInt8)
    (form : ReleaseSliceFields.Form) (raw rest : Bytes) (s : Cpu) (t : Registers)
    (pc slice : Nat) (m : RAM) (work : Work) (calls : UInt32) : Prop where
  caller : SliceCaller e t pc b m
  fits : ∀ i, t i < 2^64
  link : t 1 = address pc
  tag : t 12 = SliceOp.formCode form
  state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
    e.addr e.bytes work calls (k.reader e.activation e.dir pos (raw++rest)) e.activation.stack
  header : Mapped e.domain 24 (t 11)
  wire : Mapped e.domain (pos+(raw++rest).length) (e.caller 11+(e.activation.origin e.dir))
  input : OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir)) (pos+(raw++rest).length) m (raw++rest)
  hit : ∃ fuel, Link.AtPC e.text e.domain s fuel slice t m

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
