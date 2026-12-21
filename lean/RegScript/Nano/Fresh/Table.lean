import RegScript.Nano.Fresh.Bank
import RegScript.Nano.Storage.StoreEmbedding

namespace RegScript.NanoBase.FreshBank
open CandidateProbe OperandFrame

/-- The persistent directory and every bank header are disjoint. All
bank initializers reuse one scratch section, including on raw inputs
which declare fewer banks than the physical store can hold. -/
structure Table (n m : Nat) where
  source : Layout n m
  scratch : Layout count m
  entry : Fin 64 → Layout 140 m
  away : before source scratch
  off : ∀ i, before scratch (entry i)
  sourceFree : ∀ i, before source (entry i)
  distinct : ∀ i j, i≠j → before (entry i) (entry j)

def fill (p : Ports n) (t : Table n m) : List (Fin 64) → Body m
  | [] => .skip
  | i::is => .seq (body p i t.source t.scratch (t.entry i)) (fill p t is)

private theorem read_same (l : Layout k m) (g f : Frame m) (eq : ∀ i, g (l.pin i)=f (l.pin i)) :
    l.get g = l.get f := funext eq

theorem fill_eq (p : Ports n) (t : Table n m) (is : List (Fin 64)) (f : Frame m) :
    ∃ g, run (fill p t is) f=some g ∧ t.source.get g=t.source.get f ∧
      (∀ i, bits ((t.entry i).get g) =
        if i∈is then expected p i (t.source.get f) else bits ((t.entry i).get f)) ∧
      ∀ j, t.scratch.localPin j=none → (∀ i∈is, (t.entry i).localPin j=none) → g j=f j := by
  induction is generalizing f with
  | nil => exact ⟨f,rfl,rfl,by simp,by simp⟩
  | cons i is ih =>
    obtain ⟨h,ran,val,keep⟩ := body_eq p i t.source t.scratch (t.entry i) f t.away (t.off i)
    have src := read_same t.source h f (fun j => keep _ (t.sourceFree i j) (t.away j))
    obtain ⟨g,rest,src',cells,untouched⟩ := ih h
    refine ⟨g,by rw [fill,run,ran]; exact rest,src'.trans src,?_,?_⟩
    · intro k
      rw [cells,src]
      by_cases previous : k∈is
      · simp [previous]
      · by_cases here : k=i
        · subst k; simp [previous,val]
        · have eq := read_same (t.entry k) h f (fun j =>
            keep _ (t.distinct k i here j) (before_symm _ _ (t.off k) j))
          simp [previous,here,eq]
    · intro j scratch other
      exact (untouched j scratch (fun k mem => other k (List.mem_cons_of_mem _ mem))).trans
        (keep j (other i (List.mem_cons_self ..)) scratch)

def install (p : Ports n) (t : Table n m) : Body m := fill p t (List.finRange 64)

theorem install_eq (p : Ports n) (t : Table n m) (f : Frame m) :
    ∃ g, run (install p t) f=some g ∧ t.source.get g=t.source.get f ∧
      (∀ i, bits ((t.entry i).get g)=expected p i (t.source.get f)) ∧
      ∀ j, t.scratch.localPin j=none → (∀ i, (t.entry i).localPin j=none) → g j=f j := by
  simpa [install] using fill_eq p t (List.finRange 64) f

end RegScript.NanoBase.FreshBank
