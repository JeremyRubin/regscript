import RegScript.Nano.Control.ControlBranch

namespace RegScript.NanoBase.LoopOrdinal
open ControlBranch CandidateProbe

set_option maxRecDepth 8192

def encode (v : Nat) : Frame 8 := fun i => v.testBit i.val

private def increment : Body 8 := (List.finRange 8).foldr (fun i tail =>
  .branch i ((.literal i false : Body 8).seq tail) (.literal i true)) .skip

def bump (slot : Layout 8 m) := slot.link increment

private theorem increment_eq (v : Fin 256) :
    run increment (encode v.val) = some (encode (v.val+1)) := by
  have all : ∀ (x : Fin 256) (i : Fin 8), (run increment (encode x.val)).map (· i) =
      some ((x.val+1).testBit i.val) := by decide +kernel
  cases ran : run increment (encode v.val) with
  | none =>
    have h := all v 0; rw [ran] at h; contradiction
  | some f =>
    apply congrArg some
    funext i
    have h := all v i; rw [ran] at h; exact Option.some.inj h

theorem bump_eq (slot : Layout 8 m) (v : Nat) (h : v<256) (f : Frame m) (input : slot.get f=encode v) :
    run (bump slot) f = some (slot.put f (encode (v+1))) := by
  rw [bump,Layout.link_eq,input,increment_eq ⟨v,h⟩]; rfl

theorem bind {r : α → β → Prop} {s : γ → δ → Prop} {x : Option α} {y : Option β}
    {u : α → Option γ} {v : β → Option δ} (first : Option.Rel r x y)
    (step : ∀ a b, r a b → Option.Rel s (u a) (v b)) : Option.Rel s (x.bind u) (y.bind v) := by
  cases first with
  | none => exact .none
  | some h => exact step _ _ h

private theorem rounds (total lo count : Nat) (fits : lo+count≤total)
    (step : α → Option α) (spec : Nat → β → Option β) (rel : Nat → α → β → Prop)
    (one : ∀ i, i<total → ∀ a b, rel i a b → Option.Rel (rel (i+1)) (step a) (spec i b))
    (a : α) (b : β) (start : rel lo a b) :
    Option.Rel (rel (lo+count)) (count.foldM (fun _ _ => step) a)
      ((List.range' lo count).foldlM (fun s i => spec i s) b) := by
  induction count generalizing lo a b with
  | zero => exact .some start
  | succ k ih =>
    rw [foldM_uniform_succ,List.range'_succ,List.foldlM_cons]
    apply bind (one lo (by omega) a b start)
    intro a b next
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (lo+1) (by omega) a b next

/-- Execute one physical BATCH or REPEAT body for each release ordinal.
The body may reject. A successful body preserves its own loop slot until
the ripple increment; the final iteration may wrap the byte to zero. -/
theorem counted_eq (last : Fin 8 → Fin m) (slot : Layout 8 m) (p : Plan m) (model : Nat → σ → Option σ)
    (holds : Frame m → σ → Prop) (f : Frame m) (s : σ) (count : Nat)
    (iterations : count=(octet f last).toNat+1) (start : holds f s) (zero : slot.get f=encode 0)
    (stable : ∀ g t v, holds g t → holds (slot.put g (encode v)) t)
    (arm : ∀ i, i<count → ∀ g t, holds g t → slot.get g=encode i →
      Option.Rel (fun g' t' => holds g' t' ∧ slot.get g'=encode i) (eval p g) (model i t)) :
    Option.Rel (fun g t => holds g t ∧ slot.get g=encode count)
      (run (lower (Plan.counted last (p.seq (.action (bump slot))))) f)
      ((List.range count).foldlM (fun t i => model i t) s) := by
  have upper : count≤256 := by have := (octet f last).toNat_lt; omega
  let step := fun g => eval (p.seq (.action (bump slot))) g
  let rel := fun i g t => holds g t ∧ slot.get g=encode i
  have one i (hi : i<count) g t (rep : rel i g t) : Option.Rel (rel (i+1)) (step g) (model i t) := by
    have h := arm i hi g t rep.1 rep.2
    change Option.Rel _ ((eval p g).bind (run (bump slot))) _
    have out := bind (u := run (bump slot)) (v := fun t' => some t') h
      (fun g' t' cert => by
        rw [bump_eq slot i (by omega) g' cert.2]
        exact (Option.Rel.some ⟨stable _ _ _ cert.1,Layout.get_put ..⟩ : Option.Rel (rel (i+1)) _ _))
    simpa using out
  rw [correct,eval,← iterations,List.range_eq_range']
  simpa only [Nat.zero_add,rel,step] using rounds count 0 count (by omega) step model rel one f s ⟨start,zero⟩

end RegScript.NanoBase.LoopOrdinal
