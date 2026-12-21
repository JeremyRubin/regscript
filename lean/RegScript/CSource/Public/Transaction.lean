import Lean.Util.CollectAxioms
import RegScript.CSource.Public.Presentation
import RegScript.ZstdABI

namespace RegScript.CSource.Public

/-- A fresh workspace around authentication and one resident spend.
A denied reservation reports a host error distinct from a bad witness. -/
theorem resident_transaction (a : Workspace.Allocator) (fits : a.fits) (pre : UInt64)
    (s : Workspace.Storage) (c : Workspace.Cleanup)
    (order : BatchCursor.Order) (scratch layoutScratch : Driver.Scratch)
    (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) :
    let source := present order scratch layoutScratch (residentAuth Zstd.Native.resident) tx idx witness
    let spec := present order scratch layoutScratch (residentAuth ZstdHost.decode) tx idx witness
    let failed := (presentationFailure (Workspace.backing s (15 + pre.toNat)) ticks spec).isSome
    Workspace.withMemory a pre s c (publish a c ticks source) =
      some (Workspace.expected a pre.toNat (if failed then ReleasePublic.zero else
        BaseMode.verifyUsing ZstdHost.decode Hash.sha256 tx idx witness ticks) failed) := by
  dsimp only
  rw [Zstd.Native.resident_eq,publish_fresh a fits,resident_result]

/-- P2 additionally uses arbitrary initial page bytes and the independent
execution-read check before a physical reservation can be attempted. -/
theorem scheduled_transaction (a : Workspace.Allocator) (fits : a.fits) (pre : UInt64)
    (s : Workspace.Storage) (c : Workspace.Cleanup)
    (order : BatchCursor.Order) (scratch layoutScratch : Driver.Scratch)
    (initial : FourHNative.Memory) (tx : Host.Tx) (idx : UInt32)
    (witness : List Bytes) (ticks : UInt32) :
    let source := present order scratch layoutScratch
      (ReleaseTransport.authenticate (ZstdTransport.native initial)) tx idx witness
    let spec := present order scratch layoutScratch
      (ReleaseTransport.authenticate ZstdTransport.decode) tx idx witness
    let failed := (presentationFailure (Workspace.backing s (15 + pre.toNat)) ticks spec).isSome
    Workspace.withMemory a pre s c (publish a c ticks source) =
      some (Workspace.expected a pre.toNat (if failed then ReleasePublic.zero else
        Scheduled.verify tx idx witness ticks) failed) := by
  dsimp only
  rw [ZstdTransport.native_eq,← ZstdTransport.decode_eq,publish_fresh a fits,scheduled_result]
  rfl

open Lean in
run_cmd do
  for name in [``resident_transaction, ``scheduled_transaction, ``failure_bounds,
      ``presentation_available] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end RegScript.CSource.Public
