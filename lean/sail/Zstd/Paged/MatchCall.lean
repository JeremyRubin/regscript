import Zstd.Paged.MatchOutside
import Zstd.Paged.MatchLoop

/-! The linked paged match helper, from its prologue through the
    caller's return PC, including rejected distances and empty matches. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}


structure Region (domain : Nat → Prop) (w : Registers) (o : Output) : Prop where
  frame : Frame domain w
  layout : o.Layout domain
  ptr : w 10 = o.ptr
  visit : o.visit ≠ 0 → ∃ pc, o.visit = address pc
  record : w 2 ≤ o.ptr
  buffer : w 2 ≤ o.base
  tape : w 2 ≤ o.start
  last : o.last ≠ 0 → w 2 ≤ o.last

def Outside (w : Registers) (o : Output) (m a : RAM) : Prop :=
  ∀ i, (i < sp w+8 ∨ w 2 ≤ i) → (i < o.ptr+8 ∨ o.ptr+12 ≤ i) →
    (i < o.ptr+24 ∨ o.ptr+160 ≤ i) → (i < o.base ∨ o.base+131072 ≤ i) →
    (o.last ≠ 0 → i < o.last ∨ o.last+o.lastBytes ≤ i) → a i = m i

def Result (domain : Nat → Prop) (w : Registers) (o : Output) (m : RAM)
    (pos pc : Nat) (s : Cpu) (events : List Delivery) :=
  let result := execute o (saved w m) pos (w 11) (w 12)
  events = result.2.2 ∧ Outside w o m result.2.1 ∧
    ∃ k r, Preserved w r ∧ r 10 = result.1 ∧ Link.AtPC text domain s k pc r result.2.1

private theorem Region.entry (h : Region domain w o) (st : o.Stored m) (atPos : o.At m pos) :
    o.Stored (saved w m) ∧ o.At (saved w m) pos := by
  have := h.record
  have := h.tape
  refine ⟨st.same ?_ ?_,⟨?_,?_,?_⟩⟩
  · exact fun i l _ _ _ => saved.outside h.frame _ _ (.inr (by omega))
  · exact fun i l _ => saved.outside h.frame _ _ (.inr (by omega))
  · exact (read_same _ _ fun i l _ => saved.outside h.frame _ _ (.inr (by omega))).trans
      atPos.position
  · exact fun live =>
      (read_same _ _ fun i l _ => saved.outside h.frame _ _ (.inr (by omega))).trans
        (atPos.current live)
  intro live
  refine (read_same _ _ ?_).trans (atPos.owned live)
  intro i l _
  unfold Output.owner at l
  exact saved.outside h.frame _ _ (.inr (by omega))

private theorem dispatch (hit : Link.AtPC text domain s fuel ZstdPC.copy w m)
    (h : Region domain w o) (st : o.Stored m) (atPos : o.At m pos) (size : pos+w 12 ≤ o.size) :
    ThroughPages domain o.visit o.arg
      (LoopResult domain w (execute o (saved w m) pos (w 11) (w 12))) s := by
  obtain ⟨store,here⟩ := h.entry st atPos
  have step := startMatch hit h.frame h.layout h.ptr (by omega) here.position
  unfold Started at step
  unfold execute
  split at step
  · rename_i enter
    rw [if_pos (by omega)]
    obtain ⟨_,_,active,go⟩ := step
    exact loop go h.layout store here h.visit active enter.2.2.1 enter.1 enter.2.1 (by omega) size
  rename_i skip
  obtain ⟨k,t,fixed,status,go⟩ := step
  split
  · rename_i valid
    rw [if_pos valid] at status
    rw [run,dif_neg (by omega)]
    exact .done ⟨rfl,k,t,fixed,status,go⟩
  rename_i invalid
  rw [if_neg invalid] at status
  exact .done ⟨rfl,k,t,fixed,status,go⟩

theorem call (hit : Link.AtPC text domain s fuel ZstdPC.copy w m)
    (h : Region domain w o) (link : w 1 = address pc)
    (st : o.Stored m) (atPos : o.At m pos) (size : pos+w 12 ≤ o.size) :
    ThroughPages domain o.visit o.arg (Result domain w o m pos pc) s := by
  apply (dispatch hit h st atPos size).map
  rintro back events ⟨eq,k,t,fixed,status,go⟩
  have spills : Spills w m (execute o (saved w m) pos (w 11) (w 12)).2.1 := by
    have := h.record
    have := h.buffer
    intro i _ hi
    exact execute.outside _ _ _ _ _ i size (.inl (by omega)) (.inl (by omega))
      (.inl (by omega)) (fun nz => .inl (Nat.lt_of_lt_of_le hi (h.last nz)))
  obtain ⟨r,keep,success,exit⟩ := finishMatch h.frame link fixed spills
    (by rw [status]; exact execute.status _ _ _ _ _) go
  refine ⟨eq,?_,_,r,keep,success.trans status,exit⟩
  intro i sp loc owners buffer last
  exact (execute.outside _ _ _ _ _ i size loc owners buffer last).trans
    (saved.outside h.frame m i sp)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
