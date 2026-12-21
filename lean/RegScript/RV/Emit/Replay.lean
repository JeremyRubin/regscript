import RegScript.RVDestinationMemory
import RegScript.RV.Copy.Source
import RegScript.ZstdNativeOutput
import RegScript.ZstdReplayCopy

namespace RegScript.RVEmitLiterals
open RV64 Zstd
open RVCopyLiterals (Appended)

/-- The allocated output span agrees with replay of all logical writes,
including any unwritten tail of a reused page. -/
def Buffer (tape : ByteArray) (base size : Nat) (initial : RAM) (old : ByteArray) (mem : RAM) : Prop :=
  ∀ i < min size 131072, mem (base+i) =
    Physical.replay (Native.slotAt tape) initial (memory old.data) old.size i

variable {tape old output : ByteArray} {base size dst n : Nat} {initial mem after : RAM}

theorem Buffer.same (prior : Buffer tape base size initial old mem)
    (kept : ∀ i < min size 131072, after (base+i) = mem (base+i)) :
    Buffer tape base size initial old after :=
  fun i hi => (kept i hi).trans (prior i hi)

theorem prior_bytes (written : Appended old output after dst n) :
    ∀ i < old.size, memory output.data i = memory old.data i := by
  intro i hi
  have size := written.size
  have same := congrArg (fun bs : ByteArray => bs[i]?) written.prior
  change (output.extract 0 old.size)[i]? = old[i]? at same
  rw [getElem?_pos _ _ (by rw [ByteArray.size_extract]; omega), ByteArray.getElem_extract] at same
  simp only [Nat.zero_add] at same
  change output[i]?.getD 0 = old[i]?.getD 0
  rw [getElem?_pos _ _ (by omega), same]

/-- A literal fragment stays in one physical page. Its stores establish
the new replay bytes, while every other buffer byte retains its value. -/
theorem Buffer.append (prior : Buffer tape base size initial old mem)
    (written : Appended old output after (RVDestination.address tape base old.size) n)
    (inside : old.size%2048+n ≤ 2048)
    (outside : ∀ i < min size 131072, (base+i < RVDestination.address tape base old.size ∨
      RVDestination.address tape base old.size+n ≤ base+i) → after (base+i) = mem (base+i)) :
    Buffer tape base size initial output after := by
  intro i hi
  have saved := prior i hi
  rw [written.size, Physical.replay_append _ _ _ inside,
    Physical.replay_congr _ _ (prior_bytes written)]
  rw [Native.slotAt_eq] at saved ⊢
  unfold RVDestination.address at written outside
  split
  · let delta := i - Physical.address (pageSlot wordRead tape) old.size
    have hit := written.bytes delta (by unfold delta; omega)
    rw [show base+Physical.address (pageSlot wordRead tape) old.size+delta = base+i by
      unfold delta; omega] at hit
    change after (base+i) = output[old.size+delta]?.getD 0
    rw [hit]
    rfl
  · exact (outside i hi (by omega)).trans saved

end RegScript.RVEmitLiterals
