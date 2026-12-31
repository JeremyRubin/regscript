import Zstd.Paged.EntryState

/-! Restore each wrapper's callee-save area above the Output record.
    The decoder may have changed the entire descriptor on return. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a z : RAM}
  {v w t : Registers} {mode : Mode} {pc fuel : Nat}

def Returned (text : List Nat) (domain : Nat → Prop) (v : Registers)
    (pc value : Nat) (z : RAM) (s : Cpu) :=
  ∃ k r, Preserved v r ∧ r 10 = value ∧ Link.AtPC text domain s k pc r z

def EntryResult (text : List Nat) (domain : Nat → Prop) (mode : Mode) (v : Registers)
    (m : RAM) (pc : Nat) (s : Cpu) :=
  (¬mode.Admit v ∧ Returned text domain v pc 0 (mode.saved v m) s) ∨
  ∃ k w a, Call domain mode v m w a ∧ Link.AtPC text domain s k ZstdPC.decode w a

theorem Entry.pop (h : Entry domain mode v)
    (code : Link.Epilogue (loadLinked text 0) mode.ret mode.size mode.slots)
    (image : Link.Image text) (link : v 1 = address pc)
    (hit : Link.AtPC text domain s fuel mode.ret t z)
    (sp : t 2 = mode.stack v)
    (fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ mode.slots.map Prod.fst → t i = v i)
    (live : ∀ i, mode.output v+184 ≤ i → i < v 2 → z i = mode.saved v m i) :
    Returned text domain v pc (t 10) z s := by
  have saved : ∀ x ∈ mode.slots, x.2+8 ≤ mode.size ∧ Mapped domain 8 (t 2+x.2) ∧
      readLE z 8 (t 2+x.2) = v x.1 := by
    intro x mem
    obtain ⟨lo,hi⟩ := mode.inside x mem
    have := h.top
    rw [sp]
    refine ⟨hi, fun i low high => h.mapped i (by omega) (by omega), ?_⟩
    refine Eq.trans (read_same _ _ ?_) (Link.saved_words (size := mode.size)
      (base := mode.stack v) (m := m) h.fits (fun y proof => (mode.inside y proof).2)
      (by cases mode <;> decide) x mem)
    intro i low high
    exact live i (by unfold Mode.output; omega) (by omega)
  obtain ⟨r,same,result,back⟩ := code.run image hit (by rw [sp,h.top]) (h.fits 2) link
    (by cases mode <;> decide) (by cases mode <;> decide) (by cases mode <;> decide) fixed saved
  exact ⟨_,r,same,result,back⟩

theorem Call.restore (call : Call domain mode v m w a) (h : Entry domain mode v)
    (code : Link.Epilogue (loadLinked text 0) mode.ret mode.size mode.slots)
    (image : Link.Image text) (link : v 1 = address pc)
    (hit : Link.AtPC text domain s fuel mode.ret t z) (hold : Preserved w t)
    (live : ∀ i, w 13+184 ≤ i → i < v 2 → z i = a i) :
    Returned text domain v pc (t 10) z s := by
  refine h.pop code image link hit ((hold 2 rfl).trans call.sp)
    (fun i q ne free => (hold i q).trans (call.fixed i q ne free)) (m := m) ?_
  intro i lo hi
  rw [← call.out] at lo
  exact (live i lo hi).trans (call.saved i lo hi)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
