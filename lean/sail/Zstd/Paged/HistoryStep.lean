import Zstd.Paged.History

/-! A successful fragment changes the position and may leave the
    next destination midway through the page just installed. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {m a bytes initial next : RAM}
  {pos n count dist len : Nat}

theorem Fragment.history (h : Fragment domain o a pos n)
    (owners : o.Owners a (pos/2048+1)) (buffer : o.Buffer a initial bytes (pos+n)) :
    o.History (o.after a pos n) initial bytes (pos+n) := by
  have := h.room
  have := h.live
  have count : (pos+n+2047)/2048 = pos/2048+1 := by omega
  have mid (s : (pos+n)%2048 ≠ 0) : (pos+n)/2048 = pos/2048 := by omega
  have st : o.Stored (o.after a pos n) := by
    have := h.layout.recordTape
    exact h.stored.same (fun i _ _ away _ => store_outside _ _ _ _ _ away)
      (fun i l b => store_outside _ _ _ _ _ (by omega))
  refine ⟨st,⟨read_store _ _ _ _ (by have := h.small; omega),?_,?_⟩,?_,?_⟩
  · intro s
    rw [mid s,(h.read 152 8 (by decide) (by decide) (by decide)).2.2,h.pointer]
  · intro s
    rw [mid s]
    have owned := owners (pos/2048) (by omega)
    rw [Zstd.owner,if_pos rfl,Option.some.injEq] at owned
    refine (read_same _ _ ?_).trans owned.symm
    unfold Output.owner
    exact fun i l b => store_outside _ _ _ _ _ (by omega)
  · rw [count]
    exact owners.same (fun i l b => store_outside _ _ _ _ _ (by omega))
  intro i hi
  have := h.layout.recordBuffer
  exact (store_outside _ _ _ _ _ (by omega)).trans (buffer i hi)

theorem Output.History.installed (hist : o.History m initial bytes pos)
    (layout : o.Layout domain) (live : pos < o.size)
    (keep : ∀ i, o.ptr+24 ≤ i → i < o.ptr+152 → a i = o.install m pos i) :
    o.Owners a (pos/2048+1) :=
  (hist.owners.install layout hist.atPos live).same keep

theorem Output.Buffer.append (before : o.Buffer m initial bytes pos)
    (room : pos%2048+n ≤ 2048) (same : ∀ i, i < pos → bytes i = next i)
    (outside : ∀ i, o.base ≤ i → i < o.base+131072 →
      (i < o.address pos ∨ o.address pos+n ≤ i) → a i = m i)
    (written : ∀ i, i < n → a (o.address pos + i) = next (pos + i)) :
    o.Buffer a initial next (pos+n) := by
  intro i hi
  rw [Zstd.Physical.replay_append _ _ _ room]
  rw [o.address_eq] at outside written
  split
  · rename_i here
    have copied := written (i-Zstd.Physical.address o.slot pos) (by omega)
    rw [Nat.add_assoc,Nat.add_sub_of_le here.1] at copied
    exact copied
  rw [outside _ (by omega) (by omega) (by omega),before i hi]
  exact Zstd.Physical.replay_congr _ _ same i

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
