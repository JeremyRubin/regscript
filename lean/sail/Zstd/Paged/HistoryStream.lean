import Zstd.Paged.HistoryStep

/-! Successive fragments report the same ordered pages as the logical
    byte stream, even when the underlying slots have been reused. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {m a bytes initial next : RAM}
  {pos n count dist len : Nat}

def Output.finished (o : Output) (pos : Nat) :=
  if pos = o.size then (pos+2047)/2048 else pos/2048

def Output.report (o : Output) (bytes : RAM) (p : Nat) : Delivery :=
  let start := p*2048
  ⟨start,(List.range (min 2048 (o.size-start))).map fun j => bytes (start+j)⟩

def Output.stream (o : Output) (bytes : RAM) (pos : Nat) :=
  if o.visit = 0 then [] else (List.range (o.finished pos)).map (o.report bytes)

theorem Output.stream_congr (o : Output) (same : ∀ i, i < pos → bytes i = next i) :
    o.stream bytes pos = o.stream next pos := by
  unfold stream
  split
  · rfl
  apply List.map_congr_left
  intro p present
  rw [List.mem_range,finished] at present
  dsimp only [report]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact same _ (by split at present <;> omega)

theorem Fragment.delivered_eq (h : Fragment domain o a pos n)
    (buffer : o.Buffer a initial next (pos+n)) (endPage : due o.size (pos+n)) :
    delivered o a pos n = o.report next (pos/2048) := by
  have := h.live
  have := h.room
  have := h.size
  have span := Zstd.Physical.advance o.slot initial next h.live h.room h.size endPage
  dsimp only at span
  rw [show pos+n-pos/2048*2048 = pos%2048+n by omega] at span
  dsimp only [delivered,Output.report]
  rw [← span.1]
  congr 1
  refine Eq.trans ?_ span.2
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have := o.slot_lt (pos/2048)
  rw [Output.page,Nat.add_assoc]
  exact buffer _ (by omega)

theorem Fragment.stream (h : Fragment domain o a pos n)
    (buffer : o.Buffer a initial next (pos+n)) (same : ∀ i, i < pos → bytes i = next i) :
    o.stream bytes pos ++ deliveries o a pos n = o.stream next (pos+n) := by
  have := h.live
  have := h.size
  have := h.room
  rw [o.stream_congr same]
  by_cases enabled : o.visit ≠ 0
  · simp only [Output.stream,if_neg enabled,deliveries,Output.finished,
      if_neg (by omega : pos ≠ o.size)]
    by_cases endPage : due o.size (pos+n)
    · rw [if_pos ⟨enabled,endPage⟩,h.delivered_eq buffer endPage,
        show (if pos+n = o.size then (pos+n+2047)/2048 else (pos+n)/2048) = pos/2048+1
          by unfold due at endPage; split <;> omega,List.range_succ,List.map_append]
      rfl
    unfold due at endPage
    rw [if_neg (fun e => endPage e.2),List.append_nil,if_neg (by omega),
      show (pos+n)/2048 = pos/2048 by omega]
  simp [Output.stream,deliveries,show o.visit = 0 by omega]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
