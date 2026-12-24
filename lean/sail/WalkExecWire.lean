import WalkExecRun

/-! Track the active main bytes across the workspace writes and
  allocator. The main pointer can be interior to the original wire,
  including its end when the range is empty. -/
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

variable {wire : List UInt8} {cost : Nat}

structure ExecWire (domain : Nat → Prop) (v : Registers) (m : RAM) (p : Nat)
    (wire : List UInt8) : Prop where
  small : wire.length < 2^32
  range : p+wire.length < 2^64
  outside : p+wire.length ≤ v 2-256 ∨ v 2+22576 ≤ p
  mapped : Mapped domain wire.length p
  bytes : ∀ i b, wire[i]? = some b → readLE m 1 (p + i) = b.toNat

theorem RuntimeDirectory.mainWire
    (data : RuntimeDirectory domain v m program origin addr bytes dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (safe : OutsideDeque v origin program.length) :
    ExecWire domain v m (origin+dir.starts.1) dir.main := by
  have cut := (slices parsed).main
  have src := data.source.slice data.endPtr cut
  have := safe.1
  have := cut.inside
  have := data.endPtr
  exact ⟨src.bound, by omega, by omega, src.wireAt.mapped, src.byte⟩

theorem ExecWire.keep (data : ExecWire domain v m p wire)
    (same : ∀ k, p ≤ k → k < p+wire.length → a k = m k) : ExecWire domain v a p wire := by
  refine ⟨data.small, data.range, data.outside, data.mapped, ?_⟩
  intro i b found
  have := (List.getElem?_eq_some_iff.mp found).choose
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (data.bytes i b found)

def AwayFromWorkspace (workspace slots width p n : Nat) :=
  p+n ≤ workspace ∨ workspace+workspaceSize slots width ≤ p

theorem ExecWire.clear (data : ExecWire domain v m p wire)
    (space : ArenaSpace domain v workspace slots width)
    (safe : AwayFromWorkspace workspace slots width p wire.length) :
    ExecWire domain v (clearLengths m workspace) p wire := by
  have := space.headerSize
  unfold AwayFromWorkspace at safe
  exact data.keep (fun k lo hi => if_neg (by omega))

theorem ExecWire.allocate {zero : Bool} {contents : RAM}
    (data : ExecWire domain v m p wire)
    (fresh : p+wire.length ≤ storage ∨ storage+size ≤ p) :
    ExecWire domain v (allocationRAM m zero storage size contents) p wire :=
  data.keep (fun k lo hi => allocationRAM.outside (by omega))

theorem ExecWire.first (data : ExecWire domain v m p wire)
    (space : ArenaSpace domain v workspace slots width) (small : count ≤ 255)
    (safe : AwayFromWorkspace workspace slots width p wire.length) :
    ExecWire domain v (firstRAM v m workspace count storage p wire.length) p wire := by
  have := space.headerSize
  have := data.outside
  unfold AwayFromWorkspace at safe
  apply data.keep
  intro k lo hi
  rw [firstRAM, execRAM.keep (by omega) (by omega), storageRAM.keep (by omega) (by omega) (by omega)]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
