import RegScript.CSourceScanPass
import RegScript.CSourceLayoutOrdinal
import RegScript.NativeLayoutScopes

namespace RegScript.CSource.LayoutPass
open Step Driver Native

/-- Only active repeats own layout start/count slots. Logical repeats and
frames use opposite indexing directions from the fixed C arrays. -/
inductive Stack (scratch : Driver.Scratch) (layout : Step.Layout) :
    List Scan.Saved → List (Layout.Repeat UInt64) → Prop where
  | nil : Stack scratch layout [] []
  | branch {stop parent fs rs} (tail : Stack scratch layout fs rs) :
      Stack scratch layout (⟨false,stop,parent⟩ :: fs) rs
  | loop {stop parent fs rs} (r : Layout.Repeat UInt64) (i : Fin 36) (j : Fin 4)
      (frame : i.val = fs.length) (index : j.val = Scan.loops fs) (word : ScanStack.Frame)
      (slot : scratch.frames i = some word) (len : word.len.toNat = r.length)
      (start : layout.start j = some r.base) (n : UInt8) (count : layout.count j = some n)
      (copies : n.toNat + 1 = r.copies) (bounded : word.len.toUInt32 ≤ word.resume)
      (tail : Stack scratch layout fs rs) :
      Stack scratch layout (⟨true,stop,parent⟩ :: fs) (r :: rs)

theorem Stack.transport {scratch layout fs rs} (rep : Stack scratch layout fs rs)
    (other : Driver.Scratch) (fields : Step.Layout)
    (frames : ∀ i : Fin 36, i.val < fs.length → other.frames i = scratch.frames i)
    (starts : ∀ i : Fin 4, i.val < Scan.loops fs → fields.start i = layout.start i)
    (counts : ∀ i : Fin 4, i.val < Scan.loops fs → fields.count i = layout.count i) :
    Stack other fields fs rs := by
  induction rep with
  | nil => exact .nil
  | branch tail ih =>
    refine .branch (ih (fun i h => frames i (by simp; omega)) ?_ ?_)
    · intro i h; exact starts i (by simpa [Scan.loops] using h)
    · intro i h; exact counts i (by simpa [Scan.loops] using h)
  | @loop stop parent fs rs r i j frame index word slot len start n count copies bounded tail ih =>
    have lt : j.val < Scan.loops (⟨true, stop, parent⟩ :: fs) := by simp [Scan.loops] at index ⊢; omega
    refine .loop r i j frame index word ((frames i (by simp [frame])).trans slot) len
      ((starts j lt).trans start) n ((counts j lt).trans count) copies bounded ?_
    refine ih (fun k h => frames k (by simp; omega)) ?_ ?_
    · intro k h; exact starts k (by simp [Scan.loops] at h ⊢; omega)
    · intro k h; exact counts k (by simp [Scan.loops] at h ⊢; omega)

structure Rep (wire : Bytes) (target : UInt32) (ord : Fin 4 → Option UInt8)
    (c : Step.State μ) (s : Scan.State) (log : Native.Layout.Log UInt64) : Prop where
  reader : ScanStack.Rep c s
  offset : c.layout.offset = target
  ordinals : c.layout.ordinal = ord
  next : c.layout.next = log.counts.next
  result : c.layout.result = log.counts.selected
  stack : Stack c.slots c.layout s.frames log.repeats
  scopes : Native.Layout.Scopes wire s log

end RegScript.CSource.LayoutPass
