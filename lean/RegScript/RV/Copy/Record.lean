import RegScript.RV.Copy.Start
import RegScript.RV.Copy.Next

namespace RegScript.RVCopyLiterals
open RV64

variable {s : Registers} {m after : RAM} {lit stream pending count avail segment left bits dst : Nat}

theorem startMem.outside (p : Nat) (awayLeft : p < lit+12 ∨ lit+16 ≤ p)
    (awayAvail : p < lit+88 ∨ lit+92 ≤ p) :
    startMem m lit avail left count p = m p := by
  rw [startMem, store_outside _ _ _ _ _ awayLeft, store_outside _ _ _ _ _ awayAvail]

theorem nextMem.outside (p : Nat) (awayStream : p < lit+80 ∨ lit+84 ≤ p)
    (awayAvail : p < lit+88 ∨ lit+92 ≤ p) :
    nextMem m lit stream avail segment left p = m p := by
  unfold nextMem
  split
  · rw [store_outside _ _ _ _ _ awayAvail, store_outside _ _ _ _ _ awayStream]
  · rfl

private theorem skip_word (mem : RAM) (p v a : Nat) (away : a+4 ≤ p ∨ p+4 ≤ a) :
    readLE (storeLE mem 4 p v) 4 a = readLE mem 4 a :=
  read_same _ _ fun _ _ _ => store_outside _ _ _ _ _ (by omega)

/-- A group only changes output bytes and the current stream's bit counter.
The debits already stored by the prefix are still visible on entry to PC 141. -/
theorem group_fields (index : stream < 4) (available : avail < 2^31) (remaining : left < 2^31)
    (streamAt : readLE m 4 (lit+80) = stream) (segmentAt : readLE m 4 (lit+84) = segment)
    (separate : dst+count ≤ lit ∨ lit+92 ≤ dst)
    (outside : ∀ p, (p < dst ∨ dst+count ≤ p) →
      (p < lit+16*stream+24 ∨ lit+16*stream+28 ≤ p) →
      after p = startMem m lit avail left count p)
    (bitsAt : readLE after 4 (lit+16*stream+24) = bits) :
    readLE after 4 (lit+80) = stream ∧ readLE after 4 (lit+84) = segment ∧
    readLE after 4 (lit+88) = avail-count ∧ readLE after 4 (lit+12) = left-count ∧
    readLE after 4 (lit+16*stream+24) = bits := by
  have same (a : Nat) (zone : a = lit+12 ∨ lit+80 ≤ a ∧ a+4 ≤ lit+92) :
      readLE after 4 a = readLE (startMem m lit avail left count) 4 a :=
    read_same _ _ fun p _ _ => outside p (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, bitsAt⟩
  · rw [same _ (by omega), startMem.read (by omega) (by omega), streamAt]
  · rw [same _ (by omega), startMem.read (by omega) (by omega), segmentAt]
  · rw [same _ (by omega), startMem, skip_word _ _ _ _ (by omega), read_store _ _ _ _ (by omega)]
  · rw [same _ (by omega), startMem, read_store _ _ _ _ (by omega)]

/-- On advancing a stream, the bit count remains at the old stream's address. -/
theorem NextState.fields (state : NextState s m lit stream pending count avail segment left bits) :
    let final := nextMem m lit stream avail segment left
    readLE final 4 (lit+80) = (if avail = 0 then stream+1 else stream) ∧
    readLE final 4 (lit+84) = segment ∧ readLE final 4 (lit+88) = nextAvail avail segment left ∧
    readLE final 4 (lit+12) = left ∧ readLE final 4 (lit+16*stream+24) = bits := by
  intro final
  have index := state.index
  have width := state.width
  have same (a : Nat) (noStream : a+4 ≤ lit+80 ∨ lit+84 ≤ a) (noAvail : a+4 ≤ lit+88) :
      readLE final 4 a = readLE m 4 a :=
    read_same _ _ fun p _ _ => nextMem.outside p (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold final nextMem
    split
    · rw [skip_word _ _ _ _ (by omega), read_store _ _ _ _ (by omega)]
    · exact state.streamAt
  · rw [same _ (by omega) (by omega), state.segmentAt]
  · unfold final nextMem nextAvail
    split
    · rw [read_store _ _ _ _ (by omega)]
    · exact state.availAt
  · rw [same _ (by omega) (by omega), state.leftAt]
  · rw [same _ (by omega) (by omega), state.bitsAt]

end RegScript.RVCopyLiterals
