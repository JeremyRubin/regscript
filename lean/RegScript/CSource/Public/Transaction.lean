import Lean.Util.CollectAxioms
import RegScript.BaseModeProof
import RegScript.CSource.Workspace.Lifetime
import RegScript.Scheduled

namespace RegScript.CSource.Public

/-- One fresh workspace around authentication and a resident spend.
The input, transmitted length, decoder failure and published counters
are those of the transaction entry, including on early exits. -/
theorem resident_transaction (a : Workspace.Allocator) (fits : a.fits) (pre : UInt64)
    (s : Workspace.Storage) (available : s.available) (c : Workspace.Cleanup)
    (order : BatchCursor.Order) (scratch layoutScratch : Driver.Scratch)
    (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) :
    Workspace.withResident a pre s c (fun w finish =>
      some (ReleaseHost.presented Zstd.Native.resident
        (fun h items n => published (ReleaseVerifier.bodyIn w order scratch layoutScratch h)
          finish items n ticks) tx idx witness)) =
    some (Workspace.expected a pre.toNat
      (BaseMode.verifyUsing ZstdHost.decode Hash.sha256 tx idx witness ticks) false) := by
  apply Workspace.withResident_eq fits
  intro slots lo hi
  exact congrArg some (BaseMode.verifyZstd_eq
    ⟨Workspace.backing s slots,rfl,⟨lo,hi⟩,order,scratch,layoutScratch⟩
    available tx idx witness ticks)

/-- P2 additionally uses arbitrary initial page bytes and the independent
execution-read check before the verifier can publish a receipt. -/
theorem scheduled_transaction (a : Workspace.Allocator) (fits : a.fits) (pre : UInt64)
    (s : Workspace.Storage) (available : s.available) (c : Workspace.Cleanup)
    (order : BatchCursor.Order) (scratch layoutScratch : Driver.Scratch)
    (initial : FourHNative.Memory) (tx : Host.Tx) (idx : UInt32)
    (witness : List Bytes) (ticks : UInt32) :
    Workspace.withResident a pre s c (fun w finish =>
      some (Scheduled.present (ZstdTransport.native initial) (fun schedule host items n pool =>
        published (ExecutionReads.guarded (ReleaseVerifier.bodyIn w order scratch layoutScratch host)
          host schedule) finish items n pool) tx idx witness ticks)) =
    some (Workspace.expected a pre.toNat (Scheduled.verify tx idx witness ticks) false) := by
  apply Workspace.withResident_eq fits
  intro slots lo hi
  exact congrArg (fun entry : Host.Tx → UInt32 → List Bytes → UInt32 → PooledEntry.Observation =>
    some (entry tx idx witness ticks)) (Scheduled.source_eq
      ⟨Workspace.backing s slots,rfl,⟨lo,hi⟩,order,scratch,layoutScratch⟩ available initial)

open Lean in
run_cmd do
  for name in [``resident_transaction, ``scheduled_transaction] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end RegScript.CSource.Public
