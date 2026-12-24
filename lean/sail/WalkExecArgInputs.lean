import WalkExecArgMain
import RegScript.DirectoryArity

/-! Derive the argument limit and the main reader from the parsed
  release directory. Strengthen separation only for the extra
  64 bytes of nested stack used by the register writer. -/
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

theorem inputLimit (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (inputs : (ReleaseControl.arities dir)[index]? = some arity) : arity.toNat ≤ 15 := by
  rw [ReleaseControl.arities, List.getElem?_map] at inputs
  obtain ⟨n, found, rfl⟩ := Option.map_eq_some_iff.mp inputs
  have small := ReleaseDirectory.arity_bound parsed n (List.mem_of_getElem? found)
  exact Nat.le_trans (Nat.mod_le n 256) small

theorem mainReader.unread (parsed : ReleaseDirectory.parse program = some (dir,cost)) :
    (mainReader dir).rest program = dir.main := by
  rw [← ReleaseLocations.parse_eq] at parsed
  obtain ⟨⟨plan, fee⟩, ok, eq⟩ := Option.map_eq_some_iff.mp parsed
  cases eq
  have valid := ReleaseLocations.parse_valid ok
  change ((program.drop plan.main.start).drop 0).take
    ((ReleaseLocations.directory program plan).main.length-0) = _
  rw [valid.main_eq.1, List.drop_zero, Nat.sub_zero, List.take_length]

structure WriteSeparation (domain : Nat → Prop) (v : Registers) (workspace width origin n addr len : Nat)
    : Prop extends WriteSpace domain v where
  cells : OutsideWrite v workspace (4080+15*width)
  wire : OutsideWrite v origin n
  rom : OutsideWrite v addr len

theorem ArenaSpace.argSpace (arena : ArenaSpace domain v workspace slots width)
    (space : WriteSpace domain v) (cells : OutsideWrite v workspace (4080+15*width))
    (nonnull : p ≠ 0) (wire : OutsideWrite v p len) (outside : OutsideDeque v p len)
    (away : AwayFromWorkspace workspace slots width p len) :
    ArgSpace domain v workspace width p len := by
  have machine := arena.safe.2
  unfold AwayFromWorkspace at away
  unfold workspaceSize at away machine
  exact ⟨arena.registerSpace space cells, by omega, nonnull, wire, outside.2, by omega⟩

def mainState (dir : ReleaseControl.Directory) (stream : Bytes) (remaining : Nat) :
    ReleaseMachine.State :=
  {banks := ReleaseInterpreter.initialBanks dir.banks
   ages := List.replicate dir.cursorBanks.length 0
   stream
   remaining}

theorem mainState.balance {stream : Bytes} (enough : cost ≤ work.remaining.toNat) :
    (mainState dir stream (work.remaining.toNat-cost)).remaining =
      (bodyCost work cost).remaining.toNat := by
  have := work.remaining.toNat_lt
  have cast : cost.toUInt32.toNat = cost :=
    UInt32.toNat_ofNat_of_lt' (by change cost < 2^32; omega)
  have fits : cost.toUInt32 ≤ work.remaining := by
    rw [UInt32.le_iff_toNat_le, cast]
    exact enough
  change work.remaining.toNat-cost = (work.remaining-cost.toUInt32).toNat
  rw [UInt32.toNat_sub_of_le _ _ fits, cast]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
