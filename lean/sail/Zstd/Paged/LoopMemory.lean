import Zstd.Paged.LoopState

/-! Every output route has the same write set outside the caller's
    local scratch. In particular the new indices and reverse bit
    count survive both literal and match copies. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Loop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

variable {domain : Nat → Prop} {o : Output} {s : Cpu} {u r b t : Registers}
  {initial base seed m a z : RAM} {work room count k pc : Nat} {p rest : Pending}
  {out made : Zstd.Bytes} {stream : Zstd.SeqStream} {recent : Zstd.Recent}
  {cmd : Zstd.Command} {state : Zstd.SeqState} {steps : List ZstdBounds.Sequence}

theorem Outside.trans (first : Outside u o m a) (second : Outside u o a z) : Outside u o m z :=
  fun i stk frame loc page buf last =>
    (second i stk frame loc page buf last).trans (first i stk frame loc page buf last)

theorem Outside.spills (away : Outside u o m a) (h : Space domain u work o initial pc)
    (saved : Spills u base m) : Spills u base a := by
  have := h.region.frame
  have := h.area.record
  have := h.area.buffer
  intro i l b
  exact (away i (.inr (by omega)) (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
    (.inl (by omega)) (fun on => by have := h.area.last on; omega)).trans (saved i l b)

theorem iterationOutside (o : Output) (keep : Iter.Kept u m a) : Outside u o m a :=
  fun i stk frame _ _ _ _ => keep i (by omega) (by omega) frame

theorem routeOutside (hold : Route.Changes (sp u) o m a) : Outside u o m a :=
  fun i stk _ loc page buf last => hold i (by omega) (by omega) (by omega) (by omega)
    loc page buf last

structure Stable (u : Registers) (work : Nat) (a z : RAM) : Prop where
  stack : ∀ i, sp u+16 ≤ i → i < sp u+208 → (i < sp u+24 ∨ sp u+40 ≤ i) →
    (i < sp u+96 ∨ sp u+188 ≤ i) → z i = a i
  frame : ∀ i, u 10 ≤ i → i < u 10+37 → z i = a i
  table : ∀ i, work ≤ i → i < work+9216 → z i = a i
  input : ∀ i, u 11 ≤ i → i < u 11+u 12 → z i = a i
  below : ∀ i, i < sp u-112 → z i = a i

theorem stable (h : Space domain u work o initial pc) (hold : Route.Changes (sp u) o m a) :
    Stable u work m a := by
  have := h.region.input.top
  have := h.area.state
  have := h.area.record
  have := h.area.buffer
  have := h.area.input
  have := h.area.workspace
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i l b slot desc
    exact hold i (by omega) (by omega) slot desc (by omega) (by omega) (by omega)
      (fun on => by have := h.area.last on; omega)
  · intro i l b
    exact hold i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun on => by have := h.area.last on; omega)
  · intro i l b
    have := h.area.workBuffer
    exact hold i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun on => by have := h.area.workLast on; omega)
  · intro i l b
    have := h.area.srcBuffer
    exact hold i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun on => by have := h.area.srcLast on; omega)
  intro i b
  exact hold i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun on => by have := h.area.last on; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Loop
