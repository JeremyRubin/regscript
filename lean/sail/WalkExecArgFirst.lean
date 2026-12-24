import WalkExecArgInputs

/-! Execute a literal call at the first main instruction. The scanned
  directory supplies the arity bound and the exact bytes of main.
  Setup supplies the register file and the shared control depth. -/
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

variable {l : Site} {b id arity : UInt8} {mask dirty index backPC reader take writePC cell : Nat}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
variable {len remaining cursors : Nat} {bs tail rest : List UInt8} {next : Work}
variable {value : List UInt8} {values : List (List UInt8)}

open ReleaseBatch
variable {effects : ReleaseBatch.Effects ReleaseMachine.State} {banks : Bytes}
  {st final : ReleaseMachine.State}
variable {first : Nat} {peak : RoutineDepth.Frames} {answer : Option ReleaseMachine.State}
variable {cost : Nat} {defs : List ReleaseControl.Routine}
  {defn : ReleaseControl.Routine} {wire : List UInt8}
variable {stream : Bytes}

def FirstLiteralCall (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (l : Site) (program : Bytes)
    (dir : ReleaseControl.Directory) (addr : Nat) (bytes : List Nat) (work : Work) (cost : Nat)
    (calls : UInt32) (peak : RoutineDepth.Frames) (b id : UInt8) (bs : Bytes)
    (first len workspace width : Nat) (rest stream : Bytes) (values : List Bytes)
    (effects : ReleaseBatch.Effects ReleaseMachine.State) :=
  let initial := mainState dir stream (work.remaining.toNat-cost)
  LiteralCall text domain s v caller pc m site start owner l program dir.routines.length addr bytes
    (bodyCost work cost) calls (mainReader dir) [] ⟨0,0⟩ peak b id bs first len workspace width rest
    (loadArgs effects dir.cursorBanks (values.map Arg.literal) 0 (recordState (dispatchState initial) b))

theorem ReadyMain.loadLiterals
    (ready : ReadyMain text domain s v caller pc a z site start owner workspace width dir
      program addr bytes (bodyCost work cost) calls)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (arena : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length addr bytes.length)
    (sep : WriteSeparation domain v workspace width (caller 11) program.length addr bytes.length)
    (rom : addr ≠ 0)
    (data : RuntimeDirectory domain v a program (caller 11) addr bytes dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (recorded : Recorded v 0 a defs)
    (head : dir.main = b::id::bs) (kind : IsCall b) (funded : cost < work.remaining.toNat)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (body : (dir.starts.2.zip dir.routines)[id.toNat]? = some (first,wire))
    (summary : defs[id.toNat]? = some defn)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (model : LiteralEffects effects) (positive : arity.toNat ≠ 0)
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width)
    (headers : Headers text bytes addr start) (code : Layout text start l)
    (driver : DriverCode text site start l) (guard : Batch.Guard (loadLinked text 0) l)
    (execute : Batch.Execute (loadLinked text 0) l) (invoke : Batch.Invoke text l)
    (writer : WriteCode text l writePC cell) (ops : Batch.ArgumentCode text l reader take) :
    FirstLiteralCall text domain s v caller pc z site start owner l program dir addr bytes work cost
      calls defn.peak b id bs first wire.length workspace width rest stream values effects := by
  have full := (mainReader.unread parsed).trans head
  have space := arena.argSpace sep.toWriteSpace sep.cells input.nonnull sep.wire input.wireSafe
    apart.wire
  have constants := arena.argSpace sep.toWriteSpace sep.cells rom sep.rom input.constants apart.rom
  exact ready.walk.loadLiterals (st := mainState dir stream (work.remaining.toNat-cost))
    headers code driver guard execute invoke writer ops input.toDequeCaller full kind ready.shared
    (bodyCost.funded funded) data parsed recorded ready.table inputs body summary space constants
    ready.registers (mainState.balance (Nat.le_of_lt funded)) (fun _ _ => ready.clean) read model
    positive (inputLimit parsed inputs) capacity

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
