import Link.Image
import Link.Effects
import RegScript.RVSpills

/-! Check a sequence of register reloads, stack adjustment and ret.
The concrete link fixes the order and offsets of all restored slots. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

def Epilogue (code : List Insn) (start size : Nat) (slots : List (Nat × Nat)) : Prop :=
  ∀ op w, runSegment code op (slots.length+2) start w =
    Spill.restore op (w 2) (fun t =>
      dispatch code.length (jalrTarget (t 1) 0) (put t 2 (op.plus (t 2) size))
        (runSegment code op 0)) slots w

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {w caller : Registers} {m : RAM}
  {start size fuel pc : Nat} {slots : List (Nat × Nat)}

private theorem resets {i : Nat} (away : i ∉ slots.map Prod.fst) :
    Spill.reset caller slots w i = w i := by
  induction slots generalizing w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at away
    change Spill.reset caller xs (put w x.1 (caller x.1)) i = w i
    rw [ih away.2, put, if_neg away.1]

private theorem restore {base : Nat} {exit : Exit} {next : Registers → Trace}
    (saved : ∀ x ∈ slots, base+x.2 < 2^64 ∧ Mapped domain 8 (base+x.2) ∧
      readLE m 8 (base+x.2) = caller x.1)
    (tail : Reaches domain (next (Spill.reset caller slots w)) m exit) :
    Reaches domain (Spill.restore rv base next slots w) m exit := by
  induction slots generalizing w with
  | nil => exact tail
  | cons x xs ih =>
    obtain ⟨fits, mapped, value⟩ := saved x List.mem_cons_self
    rw [Spill.restore, show rv.plus base x.2 = base+x.2 from Nat.mod_eq_of_lt fits]
    refine Reaches.load mapped value ?_
    exact ih (fun y mem => saved y (List.mem_cons_of_mem _ mem)) tail

theorem Epilogue.run (layout : Epilogue (loadLinked text 0) start size slots)
    (image : Image text) (hit : AtPC text domain s fuel start w m)
    (top : w 2+size = caller 2) (room : caller 2 < 2^64) (link : caller 1 = address pc)
    (ra : 1 ∈ slots.map Prod.fst) (sp : 2 ∉ slots.map Prod.fst) (out : 10 ∉ slots.map Prod.fst)
    (fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = caller i)
    (saved : ∀ x ∈ slots, x.2+8 ≤ size ∧ Mapped domain 8 (w 2+x.2) ∧
      readLE m 8 (w 2+x.2) = caller x.1) :
    ∃ u, Preserved caller u ∧ u 10 = w 10 ∧
      AtPC text domain s (fuel+(slots.length+2)) pc u m := by
  let t := Spill.reset caller slots w
  have ret : t 1 = address pc := (Spill.reset_eq (.inr ra)).trans link
  have target : address pc < 2^64 := by
    obtain ⟨x, mem, eq⟩ := List.mem_map.mp ra
    rw [← link, ← eq, ← (saved x mem).2.2]
    exact read_fits _ 8 _
  refine ⟨put t 2 (caller 2), ?_, resets out, ?_⟩
  · intro i quiet
    by_cases stack : i = 2
    · subst i; rfl
    rw [put, if_neg stack]
    apply Spill.reset_eq
    by_cases spill : i ∈ slots.map Prod.fst
    · exact .inr spill
    exact .inl (fixed i quiet stack spill)
  · apply hit.then_segment image (k := slots.length+2) (by omega)
    rw [layout rv w]
    apply restore (caller := caller)
    · intro x mem
      exact ⟨by have := (saved x mem).1; omega, (saved x mem).2⟩
    unfold t at ret
    rw [ret, target_aligned target (by unfold address origin; omega),
      show rv.plus (Spill.reset caller slots w 2) size = caller 2 by
        rw [resets sp]; exact (Nat.mod_eq_of_lt (by omega)).trans top, dispatch_zero]
    exact Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
