import RegScript.NanoMachine

namespace RegScript.NanoBase

/-- Fixed pin assignments for linking a private context into the
verifier frame. The inverse identifies precisely the pins it may write. -/
structure Layout (n m : Nat) where
  pin : Fin n → Fin m
  localPin : Fin m → Option (Fin n)
  read_pin : ∀ i, localPin (pin i) = some i
  pin_read : ∀ j i, localPin j = some i → pin i = j

namespace Layout
variable (l : Layout n m)

def get (f : Frame m) : Frame n := fun i => f (l.pin i)

def put (f : Frame m) (s : Frame n) : Frame m := fun j =>
  match l.localPin j with
  | some i => s i
  | none => f j

@[simp] theorem get_put (f : Frame m) (s : Frame n) : l.get (l.put f s) = s := by
  funext i; simp [get, put, l.read_pin]

@[simp] theorem put_put (f : Frame m) (s t : Frame n) : l.put (l.put f s) t = l.put f t := by
  funext j; cases h : l.localPin j <;> simp [put, h]

theorem put_get (f : Frame m) : l.put f (l.get f) = f := by
  funext j
  cases h : l.localPin j with
  | none => simp [put, h]
  | some i => simp [put, get, h, l.pin_read _ _ h]

theorem write (f : Frame m) (s : Frame n) (i : Fin n) (b : Bool) :
    (fun j => if j = l.pin i then b else l.put f s j) =
    l.put f (fun j => if j = i then b else s j) := by
  funext j
  by_cases same : j = l.pin i
  · subst j; simp [put, l.read_pin]
  · cases h : l.localPin j with
    | none => simp [put, h, same]
    | some k =>
      have neq : k ≠ i := fun eq => same (eq ▸ (l.pin_read j k h).symm)
      simp [put, h, same, neq]

def link : Body n → Body m
  | .skip => .skip
  | .reject => .reject
  | .literal i b => .literal (l.pin i) b
  | .nand i a b => .nand (l.pin i) (l.pin a) (l.pin b)
  | .seq a b => .seq (link a) (link b)
  | .branch i a b => .branch (l.pin i) (link a) (link b)
  | .repeatN k p => .repeatN k (link p)

theorem link_put (p : Body n) (f : Frame m) (s : Frame n) :
    (run p s).map (l.put f) = run (l.link p) (l.put f s) := by
  induction p generalizing s with
  | skip | reject => rfl
  | literal i b => simp [link, run, l.write]
  | nand i a b =>
    have lookup (j : Fin n) : l.put f s (l.pin j) = s j := by simp [put, l.read_pin]
    simp only [link, run, Option.map_some, lookup, l.write]
  | seq a b ha hb =>
    rw [link, run, run, ← ha]
    cases h : run a s <;> simp [hb]
  | branch i a b ha hb =>
    cases h : s i <;> simp [run, link, put, l.read_pin, h, ← ha, ← hb]
  | repeatN k p ih => exact foldM_map (l.put f) _ _ ih k s

/-- Successful calls leave every other live register untouched. Failure
discards the complete observation, including earlier private writes. -/
theorem link_eq (p : Body n) (f : Frame m) :
    run (l.link p) f = (run p (l.get f)).map (l.put f) := by
  rw [link_put, put_get]

/-- A contiguous bounded slice of a wider frame can host any context. -/
def slice (start : Nat) (fits : start+n ≤ m) : Layout n m where
  pin i := ⟨start+i.val, by have := i.isLt; omega⟩
  localPin j := if h : start ≤ j.val ∧ j.val < start+n then some ⟨j.val-start, by omega⟩ else none
  read_pin i := by have := i.isLt; simp_all
  pin_read j i := by
    split <;> simp_all [Fin.ext_iff] <;> omega

end Layout
end RegScript.NanoBase
