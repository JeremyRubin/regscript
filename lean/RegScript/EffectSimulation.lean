import RegScript.ReleaseWords

namespace RegScript.EffectSimulation
open ReleaseWords

/-- State projection must commute with both successful steps and failure.
No initial machine, witness or arithmetic operand is fixed here. -/
def Refines (view : σ → τ) (run : Step σ α) (spec : Step τ α) : Prop :=
  ∀ s, (run s).map (fun (v,next) => (v,view next)) = spec (view s)

theorem ret (view : σ → τ) (x : α) : Refines view (pure x) (pure x) := fun _ => rfl

theorem fail (view : σ → τ) : Refines view (failure : Step σ α) failure := fun _ => rfl

theorem lifted (view : σ → τ) (x : Option α) : Refines view (liftM x) (liftM x) := by
  intro s; cases x <;> rfl

theorem require (view : σ → τ) (p : Prop) [Decidable p] :
    Refines view (guard p : Step σ Unit) (guard p) := by
  by_cases h : p <;> simp [guard,h,Refines,failure] <;> intros <;> rfl

theorem bindStep (view : σ → τ) {f : Step σ α} {g : Step τ α}
    {a : α → Step σ β} {b : α → Step τ β} (h : Refines view f g)
    (k : ∀ x, Refines view (a x) (b x)) :
    Refines view (f >>= a) (g >>= b) := by
  intro s
  change ((f s).bind (fun (v,next) => a v next)).map _ = (g (view s)).bind _
  rw [←h s]
  cases hf : f s with
  | none => rfl
  | some pair => exact k pair.1 pair.2

structure Words (view : σ → τ) (p : Effects σ) (q : Effects τ) : Prop where
  byte : Refines view p.codeByte q.codeByte
  stream : ∀ n, Refines view (p.takeStream n) (q.takeStream n)
  compact : Refines view p.compactStream q.compactStream
  source : ∀ s, Refines view (p.source s) (q.source s)
  debit : ∀ n, Refines view (p.debit n) (q.debit n)
  write : ∀ d v, Refines view (p.write d v) (q.write d v)

theorem operand {view : σ → τ} {p : Effects σ} {q : Effects τ} (r : Words view p q) :
    Refines view (ReleaseWords.operand p) (ReleaseWords.operand q) := bindStep view r.byte r.source

theorem number {view : σ → τ} {p : Effects σ} {q : Effects τ} (r : Words view p q) :
    Refines view (readNumber p) (readNumber q) :=
  bindStep view r.byte fun i => bindStep view (r.source i) fun _ => lifted view _

theorem arithmetic {view : σ → τ} {p : Effects σ} {q : Effects τ}
    (r : Words view p q) (op : UInt8) (dst : Nat) :
    Refines view (ReleaseWords.arithmetic p op dst) (ReleaseWords.arithmetic q op dst) := by
  unfold ReleaseWords.arithmetic
  by_cases mul : op = 0x20
  · subst op
    simp only [↓reduceIte,pure_bind]
    exact bindStep _ r.byte fun _ => bindStep _ (require _ _) fun _ => bindStep _ (r.debit _) fun _ =>
      bindStep _ (number r) fun _ => bindStep _ (number r) fun _ =>
        bindStep _ (r.write _ _) fun _ => r.write _ _
  · simp only [mul,↓reduceIte,pure_bind]
    apply bindStep _ (number r); intro x
    apply bindStep _ (number r); intro y
    split <;> first | apply r.write | exact bindStep _ (r.write _ _) (fun _ => r.write _ _) | exact fail view

theorem boundary {view : σ → τ} {p : Effects σ} {q : Effects τ}
    (r : Words view p q) (op : UInt8) (dst : Nat) :
    Refines view (ReleaseWords.boundary p op dst) (ReleaseWords.boundary q op dst) := by
  unfold ReleaseWords.boundary
  split
  · exact bindStep _ (r.debit _) fun _ => bindStep _ (r.stream _) fun _ => r.write _ _
  · exact bindStep _ r.compact fun _ => bindStep _ (r.debit _) fun _ => r.write _ _
  · exact bindStep _ (operand r) fun _ => bindStep _ (require _ _) fun _ =>
      bindStep _ (r.debit _) fun _ => r.write _ _
  · exact bindStep _ (operand r) fun _ => bindStep _ r.byte fun _ =>
      bindStep _ (lifted _ _) fun _ => bindStep _ (r.debit _) fun _ => r.write _ _
  · exact bindStep _ (operand r) fun _ => bindStep _ r.byte fun _ => bindStep _ (require _ _) fun _ =>
      bindStep _ (lifted _ _) fun _ => bindStep _ (r.debit _) fun _ => r.write _ _
  · exact fail view

end RegScript.EffectSimulation
