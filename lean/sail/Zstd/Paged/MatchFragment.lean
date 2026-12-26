import Zstd.Paged.MatchRun

/-! A match fragment keeps the installed owner and pointer through
    the last-use and memcpy writes. The next pointer is only needed
    on a continuation in the same page. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

variable {n : Nat}

theorem copied.record (h : o.Layout domain) (live : pos < o.size)
    (room : pos%2048+n ≤ 2048) (m : RAM) (dist i : Nat)
    (lo : o.ptr ≤ i) (hi : i < o.ptr+184) :
    copied o m pos dist n i = o.install m pos i := by
  have := h.recordBuffer
  have := o.slot_lt (pos/2048)
  rw [copied.outside _ _ _ _ _ _ (by unfold Output.address Output.page; omega)]
  exact o.note_outside _ _ _ _ live (fun nz => by have := h.recordLast nz; omega)

theorem copied.fragment (h : o.Layout domain) (st : o.Stored m) (atPos : o.At m pos)
    (visit : o.visit ≠ 0 → ∃ pc, o.visit = address pc)
    (live : 0 < n) (size : pos+n ≤ o.size) (room : pos%2048+n ≤ 2048) (dist : Nat) :
    Fragment domain o (copied o m pos dist n) pos n := by
  have start : pos < o.size := by omega
  have := o.slot_lt (pos/2048)
  have := h.recordBuffer
  have := h.bufferTape
  refine ⟨h,?_,?_,?_,live,size,room,visit⟩
  · apply ((st.install h pos).note h start dist).same
    all_goals
      intro i lo hi
      have keep := copied.outside o m pos dist n i (by unfold Output.address Output.page; omega)
      exact by intros; exact keep
  · refine (read_same _ _ ?_).trans atPos.position
    exact fun i lo hi => (copied.record h start room m dist i (by omega) (by omega)).trans
      (o.install_outside _ _ _ (by omega))
  exact (read_same _ _ fun i lo hi => copied.record h start room m dist i
    (by omega) (by omega)).trans (atPos.install h start).1

theorem copied.after (frag : Fragment domain o (copied o m pos dist n) pos n)
    (atPos : o.At m pos) :
    let next := o.after (copied o m pos dist n) pos n
    o.Stored next ∧ o.At next (pos+n) := by
  have := frag.room
  have := frag.size
  have := frag.live
  have := frag.small
  have := frag.layout.recordTape
  have := o.slot_lt (pos/2048)
  refine ⟨frag.stored.same ?_ ?_,read_store _ _ _ _ (by omega),?_,?_⟩
  · exact fun i _ _ away _ => store_outside _ _ _ _ _ away
  · exact fun i lo hi => store_outside _ _ _ _ _ (by omega)
  · intro mid
    rw [show (pos+n)/2048 = pos/2048 by omega]
    exact (read_same _ _ fun i lo hi => store_outside _ _ _ _ _ (by omega)).trans frag.pointer
  intro mid
  rw [show (pos+n)/2048 = pos/2048 by omega]
  refine (read_same _ _ ?_).trans (atPos.install frag.layout (by omega)).2
  intro i lo hi
  unfold Output.owner at lo hi
  rw [Output.after,store_outside _ _ _ _ _ (by omega)]
  exact copied.record frag.layout (by omega) frag.room _ _ _ (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
