import RegScript.RV.Match.Observer

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd

/-- The visitor may change its own state while preserving the match
frame, output record, schedule, physical history and optional use table. -/
structure Protected (h : Prefix) (f out base start last : Nat) (before after : RAM) : Prop where
  frame : ∀ p, f ≤ p → p < f+112 → after p = before p
  record : ∀ p, out ≤ p → p < out+184 → after p = before p
  tape : ∀ p, start ≤ p → p < start+h.tape.length → after p = before p
  buffer : ∀ i < min h.size 131072, after (base+i) = before (base+i)
  table : last ≠ 0 → ∀ p, last ≤ p → p < last+2*((h.size+2047)/2048) → after p = before p

theorem Protected.refl (h : Prefix) (f out base start last : Nat) (m : RAM) :
    Protected h f out base start last m m := by
  constructor <;> intros <;> rfl

variable {h : Prefix} {f out base start last : Nat} {before after : RAM}

theorem Protected.record_read (p : Protected h f out base start last before after)
    {width addr : Nat} (lo : out ≤ addr) (hi : addr+width ≤ out+184) :
    readLE after width addr = readLE before width addr :=
  read_same _ _ fun q _ _ => p.record q (by omega) (by omega)

theorem Protected.initial {pos : Nat} (p : Protected h f out base start last before after)
    (init : RVDestination.Initial before (schedule h) out base start pos) :
    RVDestination.Initial after (schedule h) out base start pos := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (p.record_read (by omega) (by omega)).trans init.position
  · exact (p.record_read (by omega) (by omega)).trans init.buffer
  · exact (p.record_read (by omega) (by omega)).trans init.pointer
  · intro j hj
    have : j < h.tape.length := by simpa [schedule, ByteArray.size] using hj
    rw [p.tape _ (by omega) (by omega)]
    exact init.bytes j hj
  · intro interior
    exact (p.record_read (by omega) (by omega)).trans (init.current interior)
  · intro s i bound owns
    exact (p.record_read (by unfold RVDestination.ownerPtr; omega)
      (by unfold RVDestination.ownerPtr; omega)).trans (init.table s i bound owns)

theorem Protected.observe {visitor ctx : Nat} (p : Protected h f out base start last before after)
    (o : Observer before out h.size visitor ctx) :
    Observer after out h.size visitor ctx := by
  apply o.same
  intro q zone
  exact p.record q (by omega) (by omega)

end RegScript.RVPagedMatch
