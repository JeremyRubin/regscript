import WalkExecTable

/-! The initial walk starts outside any definition, IF or REPEAT.
  Returning through a sequence of finished callees changes the
  active reader, but leaves the live control stack in place. -/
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

variable {cur f : Suspended} {fs : List Suspended} {l : Site}
  {b arity : UInt8} {live peak : RoutineDepth.Frames}
  {first len backPC : Nat} {calls : UInt32}
variable {gs : List Suspended}

theorem execRAM.shared :
    SharedDepth v (execRAM v m p n) (mainReader dir) ⟨0,0⟩ := by
  refine ⟨rfl, ?_, ?_, by decide⟩
  all_goals
    dsimp only [execRAM, initReader]
    rw [show execView v 12 = v 2+10088 from rfl]
  · iterate 4 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact read_store _ _ _ _ (by decide)

theorem DriverWrites.table (same : DriverWrites v a m) : TableIntact v a m :=
  fun k h => same k (by omega) (by omega) (by omega) (by omega)

theorem DriverWrites.control (same : DriverWrites v a m) (shared : SharedDepth v m cur live)
    (initial : readLE m 4 (v 2+10548) = cur.depth) (final : readLE a 4 (v 2+10548) = f.depth) :
    SharedDepth v a f live := by
  have keep (k : Nat) (lo : v 2+10548 ≤ k) : a k = m k :=
    same k (by omega) (by omega) (by omega) (by omega)
  exact ⟨final.symm.trans ((read_same _ _ (fun k lo _ => keep k lo)).trans
    (initial.trans shared.level)),
    (read_same _ _ (fun k lo _ => keep k (by omega))).trans shared.loops,
    (read_same _ _ (fun k lo _ => keep k (by omega))).trans shared.definition, shared.limits⟩

theorem ExecutionState.driven
    (state : ExecutionState domain v m origin program count addr bytes work calls cur fs)
    (entry : DequeCaller domain v caller pc) (same : DriverWrites v a m)
    (result : DriverState domain v a origin program count f gs) :
    ExecutionState domain v a origin program count addr bytes work calls f gs := by
  have := state.rom.outside.1
  have := entry.top
  have := entry.high
  have := entry.machine
  refine ⟨result, state.budget.keep ?_, state.rom.keep ?_, state.outside⟩
  all_goals exact fun k lo hi => same k (by omega) (by omega) (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
