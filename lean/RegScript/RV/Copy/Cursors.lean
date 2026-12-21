import RegScript.RV.Copy.Area
import RegScript.RV.Copy.Request

namespace RegScript.RVCopyLiterals
open RV64 Zstd

/-- One live reverse stream and its backing bytes in the original input. -/
structure LaneAt (m : RAM) (sp lit dst n stream : Nat) (l : Lane) : Prop where
  index : stream < 4
  live : 0 < l.avail
  buffer : l.base+l.input.size ≤ 2^64
  backed : l.bits ≤ 8*l.input.size
  fits : l.bits < 2^31
  away : dst+n ≤ l.base ∨ l.base+l.input.size ≤ dst
  safe : lit+92 ≤ l.base ∨ l.base+l.input.size ≤ lit
  stack : sp+64 ≤ l.base ∨ l.base+l.input.size ≤ sp
  address : readLE m 8 (lit+16*stream+16) = l.base
  remaining : readLE m 4 (lit+16*stream+24) = l.bits
  data : ∀ i < l.input.size, (m (l.base+i)).toNat = byteAt l.input i

/-- The first lane may be partially consumed. Each later lane starts
with the smaller of the segment size and the remaining literal count.
The list ends at the last live lane. -/
inductive Cursors (m : RAM) (sp lit dst n segment : Nat) :
    Nat → Nat → Nat → List Lane → Prop
  | nil {i} : Cursors m sp lit dst n segment i 0 0 []
  | cons {i left l rest} (lane : LaneAt m sp lit dst n i l) (bound : l.avail ≤ left)
      (tail : Cursors m sp lit dst n segment (i+1) (left-l.avail) (min segment (left-l.avail)) rest) :
      Cursors m sp lit dst n segment i left l.avail (l::rest)

variable {m after : RAM} {tree : Huffman} {sp lit f work dst n i left avail segment : Nat}
  {l : Lane} {ls : List Lane}

theorem Cursors.live (c : Cursors m sp lit dst n segment i left avail ls) :
    ∀ a ∈ ls, 0 < a.avail := by
  induction c with
  | nil => simp
  | cons lane _ _ ih => exact List.forall_mem_cons.mpr ⟨lane.live, ih⟩

theorem Cursors.advance (c : Cursors m sp lit dst n segment i left avail ls)
    (a : Nat) (le : a ≤ n) (same : ∀ p, Readable sp lit dst n p → after p = m p)
    (fields : ∀ p, lit+16*i+16 ≤ p → p < lit+80 → after p = m p) :
    Cursors after sp lit (dst+a) (n-a) segment i left avail ls := by
  induction c with
  | nil => exact .nil
  | @cons i left l rest lane bound tail ih =>
    have idx := lane.index
    have away := lane.away
    have safe := lane.safe
    have stack := lane.stack
    refine .cons ⟨idx, lane.live, lane.buffer, lane.backed, lane.fits, by omega,
      safe, stack, ?_, ?_, ?_⟩ bound (ih ?_)
    · exact (read_same _ _ fun p _ _ => fields p (by omega) (by omega)).trans lane.address
    · exact (read_same _ _ fun p _ _ => fields p (by omega) (by omega)).trans lane.remaining
    · intro j hj
      rw [same _ (by unfold Readable; omega), lane.data j hj]
    · exact fun p lo hi => fields p (by omega) hi

theorem LaneAt.window (lane : LaneAt m sp lit dst n i l)
    (layout : Layout sp lit f work dst n) (table : TableMemory m tree f work)
    (enough : n ≤ left) (small : left < 2^31) :
    Window (startMem m lit l.avail left (min n l.avail)) tree l.input
      (lit+16*i) l.base f work dst (min n l.avail) l.bits := by
  have idx := lane.index
  have record := layout.record
  have room := layout.room
  have a := layout.frameAway
  have b := layout.tableAway
  have c := layout.separate
  have d := lane.away
  have e := layout.frameSafe
  have g := layout.tableSafe
  have h := lane.safe
  have loaded : TableMemory (startMem m lit l.avail left (min n l.avail)) tree f work :=
    table.same layout (fun p hp => startMem.outside p
      (by have := hp.2.1; omega) (by have := hp.2.1; omega))
  refine ⟨loaded.filled, by omega, lane.buffer, lane.backed, lane.fits, by omega,
    layout.header, layout.table, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, ?_, ?_, ?_, loaded.logAt, loaded.workAt, loaded.stored⟩
  · rw [startMem.read (by omega) (by omega), lane.address]
  · rw [startMem.read (by omega) (by omega), lane.remaining]
  · intro j hj
    rw [startMem.outside _ (by omega) (by omega), lane.data j hj]

end RegScript.RVCopyLiterals
