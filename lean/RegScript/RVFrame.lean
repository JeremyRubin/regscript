import RegScript.RVLinked
import RegScript.RVRam

namespace RegScript.RV64

/-- A legal return address points outside the image, is word aligned,
and fits the register. The caller supplies it through ra. -/
structure ReturnAddress (words ra : Nat) : Prop where
  fits : ra < 2^64
  aligned : ra % 4 = 0
  outside : ¬ (origin ≤ ra ∧ ra < address words)

theorem return_to_caller {words value : Nat} {entry s : Registers}
    (valid : ReturnAddress words (entry 1)) (keep : Preserved entry s)
    (result : s 10 = value) (next : Nat → Registers → Trace) :
    (dispatch words (jalrTarget (s 1) 0) s next).reaches [] (Returned entry value) := by
  rw [keep 1 rfl, target_aligned valid.fits valid.aligned, dispatch,
    if_neg (fun h => h valid.aligned), if_neg valid.outside]
  exact ⟨rfl, result, keep⟩

private theorem resume {code : List Insn} {pc : Nat} (inside : pc < code.length)
    (s : Registers) (k : Nat) (link : s 1 = address pc) (fits : address pc < 2^64) :
    dispatch code.length (jalrTarget (s 1) 0) s (execute rv code k) = execute rv code k pc s := by
  have align : address pc % 4 = 0 := by unfold address origin; omega
  have hit : origin ≤ address pc ∧ address pc < address code.length := by unfold address; omega
  rw [link, target_aligned fits align, dispatch, if_neg (fun h => h align), if_pos hit,
    show (address pc - origin) / 4 = pc by unfold address; omega]

/-- Resume the caller at the return address computed by the linked code.
The continuation sees all remaining instructions including unused fuel. -/
theorem compose_call {leaf image : List Insn} {base pc n spare value : Nat} {r : Registers}
    {events rest : List Event} {finish : Trace → Prop}
    (link : embedded leaf image base = true)
    (proof : (run rv leaf n 0 r).matches events value)
    (entry : r 1 = address pc) (inside : pc < image.length) (fits : address pc < 2^64)
    (after : ∀ s k, spare ≤ k → Preserved r s → s 10 = value →
      (execute rv image k pc s).reaches rest finish) :
    (execute rv image (spare + n) base r).reaches (events ++ rest) finish := by
  rw [Nat.add_comm spare]
  apply compose (pc := 0) link proof
  intro s k hk save result
  rw [resume inside s k ((save 1 rfl).trans entry) fits]
  exact after s k hk save result

theorem Trace.drive_prefix {events : List Event} {m : RAM} {t : Trace} {finish : Trace → Prop}
    (proof : t.prefix events finish) (reads : consistent events m) :
    ∃ next, finish next ∧ t.drive m = next.drive (applyStores events m) := by
  induction events generalizing m t with
  | nil => exact ⟨t, by simpa only [Trace.prefix] using proof, rfl⟩
  | cons e es ih =>
    cases e <;> cases t <;> simp only [Trace.prefix] at proof <;> try contradiction
    · obtain ⟨rfl, rfl, _, more⟩ := proof
      obtain ⟨value, ok⟩ := reads
      rw [Trace.drive, value]
      exact ih more ok
    · obtain ⟨rfl, rfl, rfl, more⟩ := proof
      rw [Trace.drive]
      exact ih more reads

/-- Resume a linked caller with exactly the RAM produced by the leaf.
The actual return PC must be inside the image. -/
theorem compose_drive {leaf image : List Insn} {base pc n spare value : Nat} {r : Registers}
    {events : List Event} {m : RAM}
    (link : embedded leaf image base = true)
    (proof : (run rv leaf n 0 r).matches events value) (reads : consistent events m)
    (entry : r 1 = address pc) (inside : pc < image.length) (fits : address pc < 2^64) :
    ∃ s k, spare ≤ k ∧ Preserved r s ∧ s 10 = value ∧
      (execute rv image (spare+n) base r).drive m =
        (execute rv image k pc s).drive (applyStores events m) := by
  let done := fun t => ∃ s k, spare ≤ k ∧ Preserved r s ∧ s 10 = value ∧
    t = execute rv image k pc s
  have segment := compose_prefix (finish := done) (spare := spare) link proof
    (fun s k fuel keep result =>
      ⟨s, k, fuel, keep, result, resume inside s k ((keep 1 rfl).trans entry) fits⟩)
  obtain ⟨_, ⟨s, k, fuel, keep, result, rfl⟩, run⟩ := Trace.drive_prefix segment reads
  rw [Nat.add_comm spare]
  exact ⟨s, k, fuel, keep, result, run⟩

theorem put_same {r : Registers} {i v : Nat} (eq : r i = v) : put r i v = r := by
  funext j
  by_cases h : j = i <;> simp [put, h, eq]

/-- Both callers below save ra and s0 in their frame and adjust sp.
All other protected registers must agree throughout the call. -/
def Untouched (entry s : Registers) : Prop :=
  ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 8 → volatile i = false → s i = entry i

theorem Untouched.refl (entry : Registers) : Untouched entry entry := fun _ _ _ _ _ => rfl

theorem Untouched.update {entry s : Registers} {d v : Nat} (h : Untouched entry s)
    (ok : d = 1 ∨ d = 2 ∨ d = 8 ∨ volatile d = true) :
    Untouched entry (put s d v) := by
  intro i ha hb hc hv
  have ne : i ≠ d := by
    intro eq
    subst d
    simp [ha,hb,hc,hv] at ok
  simpa [put, ne] using h i ha hb hc hv

theorem Untouched.call {entry r s : Registers} (h : Untouched entry r)
    (safe : Preserved r s) : Untouched entry s :=
  fun i ha hb hc hv => (safe i hv).trans (h i ha hb hc hv)

theorem Untouched.restore {entry s : Registers} (h : Untouched entry s)
    (ra : s 1 = entry 1) (sp : s 2 = entry 2) (fp : s 8 = entry 8) : Preserved entry s := by
  intro i hv
  by_cases a : i = 1
  · rwa [a]
  by_cases b : i = 2
  · rwa [b]
  by_cases c : i = 8
  · rwa [c]
  exact h i a b c hv

end RegScript.RV64
