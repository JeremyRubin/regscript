import RegScript.Nano.Control.ControlBranch
import RegScript.Nano.Circuit.Wiring

namespace RegScript.NanoBase.Layout

private def runLoad (src : Layout a m) (dst : Layout b m) (wire : Fin b → Source a) (f : Frame m) :=
  run (src.load dst wire (List.finRange b)) f

private theorem outside (src : Layout a m) (dst : Layout b m) (lo hi : Nat)
    (srcPos : src.offset = some lo) (dstPos : dst.offset = some hi)
    (disjoint : lo+a ≤ hi ∨ hi+b ≤ lo) (i : Fin a) : dst.localPin (src.pin i) = none := by
  cases loc : dst.localPin (src.pin i) with
  | none => rfl
  | some j =>
    have same := congrArg Fin.val (dst.pin_read _ _ loc)
    rw [src.at_offset _ srcPos, dst.at_offset _ dstPos] at same
    have := i.isLt
    have := j.isLt
    omega

theorem load_outside (src : Layout a m) (dst : Layout b m) (wire : Fin b → Source a)
    (pins : List (Fin b)) (f g : Frame m) (j : Fin m) (off : dst.localPin j = none)
    (ran : run (src.load dst wire pins) f = some g) : g j = f j := by
  induction pins generalizing f with
  | nil => cases ran; rfl
  | cons i rest ih =>
    have diff : j ≠ dst.pin i := fun h => by simp [h,dst.read_pin] at off
    change (run _ f).bind (run (src.load dst wire rest)) = _ at ran
    obtain ⟨mid,one,many⟩ := Option.bind_eq_some_iff.mp ran
    rw [ih mid many]
    cases w : wire i <;> simp only [w,run,copyBit_eq,Option.some.injEq] at one <;>
      subst mid <;> simp [diff]

private def viewLoad (src : Layout a m) (dst : Layout b m) (wire : Fin b → Source a) (f : Frame m) :=
  let ordered := fun () => run (src.load dst wire (List.finRange b)) f
  match src.offset, dst.offset with
  | some lo, some hi =>
    if lo+a ≤ hi ∨ hi+b ≤ lo then some (dst.put f (fun i => (wire i).read (src.get f)))
    else ordered ()
  | _, _ => ordered ()

@[csimp] private theorem runLoad_eq : @runLoad = @viewLoad := by
  funext a m b src dst wire f
  dsimp only [viewLoad]
  split
  · rename_i lo hi s d
    split
    · rename_i apart
      exact load_all src dst (outside src dst lo hi s d apart) wire f
    · rfl
  · rfl

/-- Disjoint physical slices can read the incoming source frame on demand.
Overlapping or noncontiguous layouts use the ordered scalar writes. -/
def loadPlan (src : Layout a m) (dst : Layout b m) (wire : Fin b → Source a) : ControlBranch.Plan m :=
  let copy : ControlBranch.Checked m :=
    { body := fun _ => src.load dst wire (List.finRange b)
      evaluate := runLoad src dst wire
      correct := fun _ => rfl }
  .checked (copy.withRegions [.layout dst] fun f g ran i miss => by
    exact load_outside src dst wire _ f g i (PinRegion.local_none (miss _ (by simp))) ran)

@[simp] theorem eval_loadPlan (src : Layout a m) (dst : Layout b m) (wire : Fin b → Source a) (f : Frame m) :
    ControlBranch.eval (src.loadPlan dst wire) f = run (src.load dst wire (List.finRange b)) f := rfl

private def runFill (dst : Layout b m) (v : Frame b) (f : Frame m) :=
  run (dst.link (Product.constant v)) f

private def viewFill (dst : Layout b m) (v : Frame b) (f : Frame m) := some (dst.put f v)

@[csimp] private theorem runFill_eq : @runFill = @viewFill := by
  funext b m dst v f
  simp [runFill,viewFill,link_eq,Product.constant_eq]

def fillPlan (dst : Layout b m) (v : Frame b) : ControlBranch.Plan m :=
  let action : ControlBranch.Checked m := {
    body := fun _ => dst.link (Product.constant v)
    evaluate := runFill dst v
    correct := fun _ => rfl }
  .checked (action.withRegions [.layout dst] fun f g ran i miss => by
    change runFill dst v f = some g at ran
    rw [runFill_eq] at ran
    cases ran
    have off : dst.localPin i = none := PinRegion.local_none (miss _ (by simp))
    simp [put,off])

@[simp] theorem eval_fillPlan (dst : Layout b m) (v : Frame b) (f : Frame m) :
    ControlBranch.eval (dst.fillPlan v) f = run (dst.link (Product.constant v)) f := rfl

@[simp] theorem lower_loadPlan (src : Layout a m) (dst : Layout b m) (wire : Fin b → Source a) :
    ControlBranch.lower (src.loadPlan dst wire) = src.load dst wire (List.finRange b) := rfl

@[simp] theorem lower_fillPlan (dst : Layout b m) (v : Frame b) :
    ControlBranch.lower (dst.fillPlan v) = dst.link (Product.constant v) := rfl

end RegScript.NanoBase.Layout
