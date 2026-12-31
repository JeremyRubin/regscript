import WalkExecAllExtensionEntry
import WalkExecAllServiceInitial
import WalkExecAllServiceRun

/-! The SHA-256 handlers share the service table, reader, and program
  counter convention of the other extension calls. The packed entry
  has consumed the extra policy byte before the call. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word txget : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {svc : Link.Services} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b field sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {w t u v : Registers} {a m z : RAM} {s : Cpu} {st : State}

def StreamBody (svc : Link.Services) (e : Main) (lengths storage : Nat)
    (host : ReleaseMachine.Host) (defs : List Routine) (ext : Nat) : Prop :=
  ∀ {k pos b args rest st s a m work calls cursor w t u},
    b.toNat / 16 = 1 →
    Extensions.Opcode.stream.frame (b.toNat%16) (args++rest) = some (.op args rest) →
    InstalledServices e svc →
    ExtensionEntry e lengths storage k (pos+1) (args++rest) b st s a m work calls cursor
      (ext+26) w t u →
    ServiceRun svc (e.model (invariant e (Cells e lengths storage))
      (Extensions.services svc.txContext host) defs) s
      ((Extensions.services svc.txContext host).ordinary k.ids pos b args st)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest)

def TapBody (svc : Link.Services) (e : Main) (lengths storage : Nat)
    (host : ReleaseMachine.Host) (defs : List Routine) (ext : Nat) : Prop :=
  ∀ {k pos b args rest st s a m work calls cursor w t u},
    b.toNat / 16 = 11 →
    Extensions.Opcode.tapBranch.frame (b.toNat%16) ((0x32::args)++rest) =
      some (.op (0x32::args) rest) →
    (∃ ptr, readLE a 8 (e.v 10+8) = ptr ∧ ServiceTable e svc a ptr) →
    ExtensionEntry e lengths storage k (pos+2) (args++rest) b st s a m work calls cursor
      (ext+60) w t u →
    ServiceRun svc (e.model (invariant e (Cells e lengths storage))
      (Extensions.services svc.txContext host) defs) s
      ((Extensions.services svc.txContext host).ordinary k.ids pos b (0x32::args) st)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+(0x32::args).length) rest)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
