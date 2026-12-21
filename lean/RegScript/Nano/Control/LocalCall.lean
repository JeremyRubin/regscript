import RegScript.Nano.Control.Call

namespace RegScript.NanoBase.Circuit
open Std.Tactic.BVDecide

/-- Run the exact local gate program once on its own array. Loading the
caller and publishing both scratch and output uses the same pin layout
as the relocated body, including every intermediate gate. -/
def WordProgram.localCall (p : WordProgram w) (args : Layout a n) (scratch : Layout p.size n)
    (out : Layout w n) (wire : BVBit → Source a) (f : Frame n) : Option (Frame n) :=
  let initial := fun i => ((p.atom i).elim (.literal false) wire).read (args.get f)
  (runVector p.body (Vector.ofFn initial)).map fun v =>
    let g := readVector v
    out.put (scratch.put f g) (fun i => g (p.output i))

theorem WordProgram.localCall_eq (p : WordProgram w) (args : Layout a n) (scratch : Layout p.size n)
    (out : Layout w n) (wire : BVBit → Source a) (f : Frame n)
    (away : ∀ i,scratch.localPin (args.pin i)=none) (apart : ∀ i,out.localPin (scratch.pin i)=none) :
    run (p.call args scratch out wire) f=p.localCall args scratch out wire f := by
  let initial := fun i => ((p.atom i).elim (.literal false) wire).read (args.get f)
  have h := runVector_eq p.body (Vector.ofFn initial)
  rw [show readVector (Vector.ofFn initial)=initial from by funext i; simp [readVector]] at h
  rw [WordProgram.call,run,Layout.load_all args scratch away,Option.bind_some,run,←Layout.link_put]
  change ((run p.body initial).map (scratch.put f)).bind _ = _
  rw [←h,WordProgram.localCall]
  cases hv : runVector p.body (Vector.ofFn initial) with
  | none => rfl
  | some v =>
    change run (scratch.load out (fun i => .pin (p.output i)) (List.finRange w)) (scratch.put f (readVector v))=_
    rw [Layout.load_all scratch out apart,Layout.get_put];rfl

end RegScript.NanoBase.Circuit
