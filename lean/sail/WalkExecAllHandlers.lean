import WalkExecAllRoutineFrame
import WalkExecAllBranch
import WalkExecAllLoop
import WalkExecAllReturn
import WalkExecAllDecode
import WalkExecAllCells

/-! Only ordinary operations and special atoms remain after accounting
  for the linked walker, including all nested control and short budgets. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge Native.Execute

variable {svc : Link.Services} {e : Main} {k parent : Scope} {pos j cursor stop i : Nat} {wire tail body rest : Bytes}
  {s : Cpu} {a z : RAM} {work : Work} {calls : UInt32} {st : State}
  {effects : ReleaseControl.Effects State} {defs : List Routine}
  {l : BatchId.Site} {policy take reader : Nat} {last sel : UInt8}

structure Atoms (svc : Link.Services) (e : Main) (data : Payload) (effects : ReleaseControl.Effects State)
    (defs : List Routine) : Prop where
  ordinary : ∀ {k : Scope} {pos b tail args rest loops},
    Extensions.reader e.dir none loops b tail = some (.ordinary (.op args rest)) →
    ServicePaidStep svc e (invariant e data) effects defs k pos b tail (effects.ordinary k.ids pos b args)
      (e.live (invariant e data) k (pos+1+args.length) rest)
  special : ∀ {k : Scope} {pos b tail atom rest loops},
    Extensions.reader e.dir e.activation.definition loops b tail = some (.special atom rest) →
    ServicePaidStep svc e (invariant e data) effects defs k pos b tail
      (fun u => runAtom effects (invokeFuel effects defs (e.dir.routines.length-e.activation.stack.length)) k.ids k.ifs pos u atom)
      (e.live (invariant e data) k (pos+1+tail.length-rest.length) rest)

variable {data : Payload} {lengths storage fee : Nat} {stream : Bytes}

theorem Control.steps (ctrl : Control e data)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (linked : BranchCode e.text e.bytes e.addr e.start reader)
    (model : MeteredEffects effects) (atoms : Atoms svc e data effects defs) :
    Steps svc (e.model (invariant e data) effects defs) := by
  have d : Dispatch e effects := ⟨code.headers, code.finish, ctrl.entry, model.unit⟩
  refine ⟨fun read live =>
    let decoded := routineFrame read (by simp)
    d.ordinary decoded (atoms.ordinary decoded) live,
    fun read live => d.special (routineFrame read (by simp)) (atoms.special read) live, ?_,
    fun le live => (ctrl.join code le live).services, ?_,
    fun more live => (ctrl.rewind code more live).services, fun live => (ctrl.leave code live).services⟩
  · intro k pos b tail cond n yes no rest loops st s room parsed live
    obtain ⟨rfl, bs, x, rfl, read, rfl, rfl, rfl, rfl⟩ := decodeBranch (routineFrame parsed (by simp))
    exact (ctrl.branch code linked model room read live).services
  · intro k pos b tail last body rest loops st s room parsed live
    obtain ⟨rfl, x, read, rfl, rfl, rfl⟩ := decodeLoop (routineFrame parsed (by simp))
    exact (ctrl.loop code model room read live).services

theorem Cells.handlers (top : e.activation = .main)
    (steps : Steps svc (e.model (invariant e (Cells e lengths storage)) effects defs)) :
    e.handlers svc effects defs stream fee lengths storage := by
  refine ⟨_, steps, ?_⟩
  intro s a cursor _ regs clear banks rows cursors backing
  exact ⟨trivial, Cells.initial regs (by unfold Protected; rw [top]; exact clear) banks rows cursors backing⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
