import WalkRuntimeDirectory

/-! The body pass replaces descriptor sizes with spans. It cannot
  overwrite the masks or the initialized bank rows. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {base layout raw cap cursors count : Nat}
variable {p k size : Nat} {dir : ReleaseControl.Directory}
open ReleaseDirectory (Bank)

open NanoBase.DirectorySpans
variable {plan : Plan} {cost : Nat} {b : RAM}

theorem FieldRows.returnMasks (rows : FieldRows v a 0 plan.descriptors)
    (bodies : SpanWrites v 0 b a) (main : SpanChanges v (v 2+8) z b)
    (parsed : ReleaseLocations.parse program = some (plan,cost)) :
    ReturnMasks v z (ReleaseLocations.directory program plan) := by
  intro i mask found
  have facts := NanoBase.DirectorySpans.facts (planParse parsed)
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  rw [facts.returns] at bound
  have := facts.routines
  change (plan.descriptors.map ReleaseDirectory.Descriptor.returns)[i]? = some mask at found
  rw [List.getElem?_map] at found
  obtain ⟨field, present, rfl⟩ := Option.map_eq_some_iff.mp found
  have stored := (rows i field present).mask
  rw [Nat.zero_add] at stored
  refine (read_same _ _ ?_).trans stored
  intro k lo hi
  unfold row at lo hi
  exact (main k (by omega) (by omega)).trans
    (bodies k (by omega) (by intro j _ h; unfold row; omega))

theorem BankStorage.afterFields (storage : BankStorage v m banks used)
    (fields : FieldsWritten v 0 a m) (bodies : SpanWrites v 0 b a)
    (main : SpanChanges v (v 2+8) z b) : BankStorage v z banks used := by
  apply storage.keep _ (fields.localOnly.trans (bodies.localOnly.trans main.localOnly))
  intro k lo hi
  exact (main k (by omega) (by omega)).trans
    ((bodies k (by omega) (by intro j _ h; unfold row; omega)).trans
      (fields.bank k lo (by omega)))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
