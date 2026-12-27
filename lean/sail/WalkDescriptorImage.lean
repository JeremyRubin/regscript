import WalkDescriptorReject

/-! Preserve the single bank image during descriptor decoding. Only the
  bank counts and indices are inputs. All signature bytes are outputs. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel dest pc reader slot i j n value size : Nat}
  {xs ys tail : ReleaseDirectory.Wire} {b : Compute.Byte}
  {result : Option (Nat × ReleaseDirectory.Wire)} {word byte addr : Nat}
  {program : List UInt8} {dir : ReleaseControl.Directory}
  {field : ReleaseDirectory.Descriptor} {fields : List ReleaseDirectory.Descriptor}
variable {first : Bool} {part : FieldPart}
variable {lo hi : Compute.Byte}
variable {answer : Option (ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}
variable {caller : Registers} {total : Nat}
variable {batch : Option (List ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}
variable {take cost : Nat} {plan : NanoBase.DirectorySpans.Plan}
variable {hdr : Compute.Header} {banks : List ReleaseDirectory.Bank} {used : Nat}

def OutsideFields (v : Registers) (size key : Nat) :=
  key+size ≤ v 2 ∨ v 2+18396 ≤ key

structure BankState (domain : Nat → Prop) (v : Registers) (m : RAM) (program : List UInt8)
    (origin addr : Nat) (bytes : List Nat) (n : Nat) : Prop where
  source : Source domain v origin addr bytes program m
  constants : OutsideFields v bytes.length addr
  machine : Cell domain v m 8 (v 10+344) (poolBase v)
  pool : OutsideFields v 8 (v 10+344)
  count : readLE m 4 (v 2+9728) = n
  calls : readLE m 4 (v 2+10032) = 0
  masksClear : readLE m 4 (v 2+10056) = 0

structure BankImage (domain : Nat → Prop) (v : Registers) (m : RAM) (program : List UInt8)
    (origin addr : Nat) (bytes : List Nat) (n : Nat) (ids : List UInt8) : Prop
    extends BankState domain v m program origin addr bytes n where
  cursors : readLE m 4 (v 2+9736) = ids.length
  bank : ∀ j (inside : j < ids.length), readLE m 1 (v 2+9776+j) = ids[j].toNat

theorem OutsideFields.spans (safe : OutsideFields v size addr) : External v size addr := by
  unfold OutsideFields at safe
  unfold External
  omega

theorem FieldsWritten.outside (change : FieldsWritten v i a m) (safe : OutsideFields v size addr) :
    ∀ k, addr ≤ k → k < addr+size → a k = m k := by
  unfold OutsideFields at safe
  exact fun k lo hi => change k (by unfold ScratchByte; omega) (by intro j _ h; unfold row; omega)

theorem FieldsWritten.bank (change : FieldsWritten v i a m)
    (k : Nat) (lo : v 2+8184 ≤ k) (hi : k < v 2+10064) : a k = m k :=
  change k (by unfold ScratchByte; omega) (by intro j _ h; unfold row; omega)

theorem Source.keepImages (src : Source domain v origin addr bytes program m)
    (wire : ∀ k, origin ≤ k → k < origin+program.length → a k = m k)
    (rom : ∀ k, addr ≤ k → k < addr+bytes.length → a k = m k) :
    Source domain v origin addr bytes program a := by
  refine ⟨src.wireAt, ?_, src.bound, src.nonnull, ⟨⟨src.rom.mapped, ?_⟩,
    src.rom.covers, src.rom.stack, src.rom.cursor⟩, src.rodata, src.room, src.stack,
    src.state, src.apart, src.ordinals, src.ordinal⟩
  · intro j b found
    have inside := List.getElem?_eq_some_iff.mp found |>.choose
    exact (read_same _ _ (fun k lo hi => wire k
      (by omega) (by omega))).trans (src.byte j b found)
  intro j inside
  exact (rom _ (by omega) (by omega)).trans (src.rom.bytes j inside)

theorem FieldRows.arities (rows : FieldRows v a 0 plan.descriptors)
    (j : Nat) (byte : UInt8)
    (found : (ReleaseControl.arities (ReleaseLocations.directory program plan))[j]? = some byte) :
    readLE a 1 (row v j+26) = byte.toNat := by
  change ((plan.descriptors.map ReleaseDirectory.Descriptor.arity).map Nat.toUInt8)[j]? =
    some byte at found
  rw [List.getElem?_map, List.getElem?_map] at found
  obtain ⟨arity, read, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨field, index, rfl⟩ := Option.map_eq_some_iff.mp read
  have stored := (rows j field index).arity
  rw [Nat.zero_add] at stored
  rw [← stored]
  exact (Nat.mod_eq_of_lt (read_fits _ 1 _)).symm


theorem BankImage.layout (data : BankImage domain v m program origin addr bytes hdr.routines
      (ReleaseLocations.directory program plan).cursorBanks)
    (bounds : FieldBounds domain v origin program.length)
    (change : FieldsWritten v 0 a m) (rows : FieldRows v a 0 plan.descriptors)
    (before : BankPrefix program hdr banks used xs) (parsed : ReleaseLocations.parse program = some (plan,cost)) :
    LayoutFields domain v a program origin addr bytes (ReleaseLocations.directory program plan) := by
  have facts := NanoBase.DirectorySpans.facts (planParse parsed)
  have bound := facts.cursors
  obtain ⟨_, _, _, _, _, _, length⟩ := before.success parsed
  have count : (ReleaseLocations.directory program plan).routines.length = hdr.routines := by
    rw [ReleaseLocations.routine_count, (planSplit parsed).2, widthsOf, List.length_map, length]
  have wire : OutsideFields v program.length origin := bounds.apart
  refine ⟨data.source.keepImages (change.outside wire) (change.outside data.constants),
    bounds.endPtr, wire.spans,
    data.constants.spans, ⟨data.machine.toRegion, (read_same _ _
      (change.outside data.pool)).trans data.machine.read⟩, data.pool.spans,
    bounds.spans.stack, (read_same _ _ ?_).trans (data.count.trans count.symm),
    (read_same _ _ ?_).trans data.cursors, fun j h => (read_same _ _ ?_).trans (data.bank j h),
    (read_same _ _ ?_).trans data.calls,
    (read_same _ _ ?_).trans data.masksClear, rows.arities⟩
  all_goals exact fun k lo hi => change.bank k (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
