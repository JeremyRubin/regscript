import Zstd.Sequence.Resolve
import Zstd.Sequence.HistorySlots
import Zstd.Sequence.Next

/-! The transition code preserves the aligned word for extracting
    the distance. The actual repeat history is part of the postcondition
    even if the resolved distance is zero. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {s : Cpu} {u w j : Registers} {a : RAM}
  {q : SequenceStart} {work room n fuel x y mb lb : Nat} {l o d : Zstd.Entry}

def commandHistory (q : SequenceStart) (off x y lb : Nat) (hist : Nat × Nat × Nat) :=
  RestrictedC.resolveProgram.eval (offsetValue q.input q.left off)
    (literalSize q off x y lb == 0) hist.1 hist.2.1 hist.2.2

structure Resolved (domain : Nat → Prop) (u w r : Registers) (before after : RAM)
    (left : Nat) (next : Nat × Nat × Nat) : Prop extends Fixed u r where
  distance : r 23 = next.1
  history : RecentAt domain after (u 10) next.1 next.2.1 next.2.2
  outside : ∀ i, i < u 10+24 ∨ u 10+36 ≤ i →
    after i = storeLE before 8 (sp u+40) left i
  same : ∀ i, i ∉ [1,5,6,7,10,11,12,13,14,15,16,17,19,23,28,29,30,31] → r i = w i

theorem ExtraReady.resolve {hist : Nat × Nat × Nat}
    (extra : ExtraReady u w work room n q o.symbol x y mb lb)
    (keep : TransitionKept w j) (bits : j 31 = commandLeft q l o d x y)
    (init : HistorySlots domain u a hist) (positive : 0 < hist.1)
    (allowed : o.symbol ≤ 17) (enough : o.symbol ≤ q.left)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1144) j (commandRAM u a q l o d x y)) :
    ∃ k r z, Resolved domain u w r (commandRAM u a q l o d x y) z (commandLeft q l o d x y)
      (commandHistory q o.symbol x y lb hist) ∧ Link.AtPC text domain s k (ZstdPC.block+1182) r z := by
  have h : HistorySlots domain u (commandRAM u a q l o d x y) hist := by
    unfold commandRAM
    split
    · exact init
    unfold nextRAM
    exact init.transition _ _ _
  have stk := (keep 2 (by decide)).trans extra.stack
  have := h.apart
  have run := zstdResolve hit (by rw [stk]; exact h.slot) h.history
    ((keep 18 (by decide)).trans extra.frame) (by omega) positive
    ((keep 10 (by decide)).trans extra.offset) ((keep 13 (by decide)).trans extra.aligned)
    allowed enough
  dsimp only at run
  rw [stk,bits,keep 22 (by decide),extra.literal] at run
  obtain ⟨k,r,z,_,distance,same,history,outside,done⟩ := run
  have kept (i : Nat) (free : i ∉ [1,5,6,7,10,11,12,13,14,15,16,17,19,23,28,29,30,31]) :
      r i = w i := by
    simp at free
    exact (same i (by simp; omega)).trans (keep i (by simp; omega))
  refine ⟨k,r,z,⟨⟨(kept 2 (by decide)).trans extra.stack,?_⟩,distance,history,outside,kept⟩,done⟩
  intro i quiet other free
  have eq := extra.kept i quiet other free
  simp [volatile] at quiet
  simp [slots] at free
  rw [kept i (by simp; omega),eq]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
