import RegScript.Nano.Circuit.Product
import RegScript.Nano.Circuit.Compile

namespace RegScript.NanoBase.Layout

/-- Place a local field inside an already linked caller layout. -/
def inside (outer : Layout m n) (inner : Layout k m) : Layout k n where
  pin i := outer.pin (inner.pin i)
  localPin j := (outer.localPin j).bind inner.localPin
  offset := do return (← outer.offset) + (← inner.offset)
  at_offset := by
    intro start h i
    cases a : outer.offset with
    | none => simp [a] at h
    | some x =>
      cases b : inner.offset with
      | none => simp [a,b] at h
      | some y =>
        simp [a,b] at h
        subst start
        exact (outer.at_offset x a _).trans (by rw [inner.at_offset y b, Nat.add_assoc])
  read_pin i := by simp [outer.read_pin,inner.read_pin]
  pin_read j i h := by
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨r,hr,hi⟩ := h
    rw [inner.pin_read _ _ hi,outer.pin_read _ _ hr]

private def physical (outer : Layout m n) (inner : Layout k m) := (inside outer inner).compact

@[csimp] private theorem inside_physical : @inside = @physical := by
  funext n m k outer inner
  exact (Layout.compact_eq _).symm

@[simp] theorem inside_get (outer : Layout m n) (inner : Layout k m) (f : Frame n) :
    (outer.inside inner).get f = inner.get (outer.get f) := rfl

@[simp] theorem inside_put (outer : Layout m n) (inner : Layout k m) (f : Frame n) (s : Frame k) :
    (outer.inside inner).put f s = outer.put f (inner.put (outer.get f) s) := by
  funext j
  cases h : outer.localPin j with
  | none => simp [inside,put,h]
  | some r =>
    have loc := outer.pin_read j r h
    cases cut : inner.localPin r <;> simp [inside,put,h,cut,get,loc]

open Compile

def row (r : Fin a) (w : Nat) : Layout w (a*w) :=
  Layout.slice (r.val*w) (by
    have z := Nat.mul_le_mul_right w r.isLt
    simpa [Nat.add_mul] using z)

@[simp] theorem row_get (r : Fin a) (s : Fin a → Frame w) :
    (row r w).get (pack s) = s r := by
  funext i
  exact congrFun (congrFun (view_pack s) r) i

private theorem pack_inj {s t : Frame (a*w)} (h : ∀ r i, view s r i=view t r i) : s=t := by
  rw [← pack_view s,← pack_view t]
  exact congrArg pack (funext fun r => funext (h r))

@[simp] theorem row_put (r : Fin a) (s : Fin a → Frame w) (v : Frame w) :
    (row r w).put (pack s) v = pack (fun j => if j=r then v else s j) := by
  apply pack_inj
  intro q i
  rw [view_pack]
  by_cases same : q=r
  · subst q
    change (row r w).get ((row r w).put _ v) i = _
    simp
  · have outside : (row r w).localPin (wire q i)=none := by
      cases eqn : (row r w).localPin (wire q i) with
      | none => rfl
      | some j =>
        have loc := (row r w).pin_read _ _ eqn
        change wire r j=wire q i at loc
        exact False.elim (same (wire_inj .. |>.mp loc).1.symm)
    change (row r w).put (pack s) v (wire q i) = _
    simp only [put,outside,if_neg same]
    exact congrFun (congrFun (view_pack s) q) i

end RegScript.NanoBase.Layout
