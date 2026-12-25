import WalkExecAllSlice
import WalkExecAllSliceRoutes
import WalkExecAllOrdinaryBodies

/-! Discharge both slice obligations. For a packed call the additional
  kind byte is part of the instruction, ahead of the borrowed fields. -/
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

theorem SliceHandler.bodies {sites : BaseSites}
    (handler : SliceHandler e lengths storage slots effects site
      policy take reader sites.slice operand source writer cell)
    (links : BaseLinks e.text e.bytes e.addr e.start sites)
    (packed : PackedCode e.text e.start byte policy sites.slice product bank) :
    SliceBodies e (Cells e lengths storage) effects defs sites := by
  constructor
  · intro k pos b raw rest st s a z work calls cursor w t r m family _ paid before base ready
    obtain ⟨_, _, instr, size, decoded, initial⟩ := base.shortSlice links family ready
    exact handler.run paid before instr size decoded initial rfl
  intro k pos b kind form raw rest _ family _ tag read st s a z work calls cursor w m paid before hit
  obtain ⟨_, _, instr, size, decoded, initial⟩ := hit.slice packed family tag read
  exact handler.run (args := kind::raw) (rest := rest) paid before instr size decoded initial
    (by rw [List.length_cons]; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
