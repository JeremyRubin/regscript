import WalkExecArgFirst

/-! Lift a first literal call through resident storage, successful
  allocation and the null allocation branch. Preserve the existing
  allocator and byte fill contracts. -/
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

theorem AfterStorage.map {safe : Nat → Prop} {post result : Cpu → RAM → Nat → Nat → Prop}
    (run : AfterStorage text domain s caller pc m site workspace slots width dir safe post)
    (step : ∀ back a owner storage,
      (∀ k, (safe storage → k < storage ∨ storage+storageBytes dir ≤ k) →
        a k = clearLengths m workspace k) →
      post back a owner storage → result back a owner storage) :
    AfterStorage text domain s caller pc m site workspace slots width dir safe result := by
  unfold AfterStorage at *
  cases plan : backing dir slots width with
  | resident =>
    rw [plan] at run
    exact step _ _ _ _ (fun _ _ => rfl) run
  | allocate zero =>
    rw [plan] at run
    obtain ⟨_, _, hit, call, resume⟩ := run
    refine ⟨_, _, hit, call, ?_⟩
    intro p contents bound clear back t ready ram same value
    have out := resume p contents bound clear back t ready ram same value
    dsimp only at out
    split
    · rename_i null
      rw [if_pos null] at out
      exact out
    rename_i live
    rw [if_neg live] at out
    exact fun fresh => step _ _ _ _ (fun _ away => allocationRAM.outside (away fresh)) (out fresh)

def FirstCallPaths (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start workspace slots width : Nat) (l : Site)
    (program : Bytes) (dir : ReleaseControl.Directory) (addr : Nat) (bytes : List Nat)
    (work : Work) (cost : Nat) (calls : UInt32) (peak : RoutineDepth.Frames)
    (b id : UInt8) (bs : Bytes) (first len : Nat) (rest stream : Bytes) (values : List Bytes)
    (effects : ReleaseBatch.Effects ReleaseMachine.State) :=
  AfterStorage text domain s caller pc m site workspace slots width dir
    (fun p => FreshRegisters v p (storageBytes dir) (caller 11) program.length addr bytes.length
      workspace slots width)
    (fun back a owner storage => Link.ThroughFills text domain (fun state =>
      FirstLiteralCall text domain state v caller pc
        (firstRAM v a workspace dir.cursorBanks.length storage (caller 11+dir.starts.1) dir.main.length)
        site start owner l program dir addr bytes work cost calls peak b id bs first len workspace
        width rest stream values effects) back)

theorem Launched.firstCall
    (run : Launched text domain s v caller pc a site start workspace slots width dir program
      addr bytes (bodyCost work cost) calls)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (arena : ArenaSpace domain v workspace slots width) (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length addr bytes.length)
    (sep : WriteSeparation domain v workspace width (caller 11) program.length addr bytes.length)
    (rom : addr ≠ 0)
    (writes : LocalWrites v a (arenaReference v caller m program work))
    (data : RuntimeDirectory domain v a program (caller 11) addr bytes dir)
    (clear : readLE a 4 (v 2+10056) = 0)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (recorded : Recorded v 0 a defs)
    (head : dir.main = b::id::bs) (kind : IsCall b) (funded : cost < work.remaining.toNat)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (body : (dir.starts.2.zip dir.routines)[id.toNat]? = some (first,wire))
    (summary : defs[id.toNat]? = some defn)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (model : LiteralEffects effects)
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width)
    (headers : Headers text bytes addr start) (code : Layout text start l)
    (driver : DriverCode text site start l) (guard : Batch.Guard (loadLinked text 0) l)
    (execute : Batch.Execute (loadLinked text 0) l) (invoke : Batch.Invoke text l)
    (writer : WriteCode text l writePC cell) (ops : Batch.ArgumentCode text l reader take) :
    FirstCallPaths text domain s v caller pc a site start workspace slots width l program dir
      addr bytes work cost calls defn.peak b id bs first wire.length rest stream values effects := by
  have empty := EmptyRegisters.afterScan input arena header writes clear
  have small := (NanoBase.DirectorySpans.facts parsed).cursors
  have launched := run.registers input.toDequeCaller arena small empty
  unfold FirstCallPaths
  apply AfterStorage.map launched
  intro back z owner storage _ fills
  exact Link.ThroughFills.map fills fun _ ready =>
    ready.loadLiterals input arena apart sep rom data parsed recorded head kind funded inputs body
      summary read model capacity headers code driver guard execute invoke writer ops

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
