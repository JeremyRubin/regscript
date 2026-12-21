import RegScript.Nano.Meter.ExecMeter
import RegScript.Nano.Control.RecordLayout
import RegScript.Nano.Circuit.Wiring

namespace RegScript.NanoBase.WalkMeter
open ExecMeter

private def seedRun (old : Layout k m) (work : Layout n m) (field : Layout k n) (seed : Frame n) (code : Body n) : Body m :=
  ((work.link (Product.constant seed)).seq
    (old.load (work.inside field) (fun i => .pin i) (List.finRange k))).seq
    ((work.link code).seq ((work.inside field).load old (fun i => .pin i) (List.finRange k)))

private theorem seedRun_full (old : Layout k m) (work : Layout n m) (field : Layout k n)
    (seed : Frame n) (code : Body n) (f : Frame m)
    (disjoint : ∀ i, work.localPin (old.pin i)=none) (apart : ∀ i, old.localPin (work.pin i)=none) :
    run (seedRun old work field seed code) f =
      (run code (field.put seed (old.get f))).map (fun x => old.put (work.put f x) (field.get x)) := by
  have off (i : Fin k) : (work.inside field).localPin (old.pin i)=none := by simp [Layout.inside,disjoint]
  have rev (i : Fin k) : old.localPin ((work.inside field).pin i)=none := apart _
  have before (x : Frame n) : old.get (work.put f x)=old.get f := by
    funext i; simp [Layout.get,Layout.put,disjoint]
  let actual := field.put seed (old.get f)
  have reset : run ((work.link (Product.constant seed)).seq
      (old.load (work.inside field) (fun i => .pin i) (List.finRange k))) f = some (work.put f actual) := by
    change (run (work.link _) f).bind _=_
    rw [Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some,Layout.load_all _ _ off]
    simp only [Layout.inside_put,Layout.get_put,before,Source.read,Layout.put_put,actual]
  have copy (x : Frame n) : run ((work.inside field).load old (fun i => .pin i) (List.finRange k)) (work.put f x) =
      some (old.put (work.put f x) (field.get x)) := by
    rw [Layout.load_all _ _ rev]
    simp only [Source.read,Layout.inside_get,Layout.get_put]
  change (run _ f).bind (fun x => (run (work.link code) x).bind _)=_
  rw [reset,Option.bind_some,Layout.link_eq,Layout.get_put]
  change ((run code actual).map _).bind _ = (run code actual).map _
  cases run code actual with
  | none => rfl
  | some x =>
    simp only [Option.map_some,Option.bind_some,Layout.put_put,copy]

private def zero : Counters := ⟨0,0,0,0⟩
def body (old : Layout 128 m) (work : Layout Width m) (cost : Counters) : Body m :=
  seedRun old work counter (initial zero cost) ExecMeter.body

private theorem observe (s : Option (Frame Width)) :
    s.map counter.get = (s.map state).map (fun v i => (encode v).getLsbD i.val) := by
  cases s with
  | none => rfl
  | some x => exact congrArg some (funext fun i => (encoded_state x i).symm)

theorem body_eq (old : Layout 128 m) (work : Layout Width m) (a d : Counters) (f : Frame m)
    (disjoint : ∀ i, work.localPin (old.pin i)=none) (apart : ∀ i, old.localPin (work.pin i)=none)
    (stored : old.get f = fun i => (encode a).getLsbD i.val) :
    (run (body old work d) f).map old.get =
      (applyDelta a d).map (fun v i => (encode v).getLsbD i.val) := by
  rw [body,seedRun_full _ _ _ _ _ _ disjoint apart,stored,initial_counter,Option.map_map]
  change (run ExecMeter.body (initial a d)).map (fun x => old.get (old.put _ (counter.get x)))=_
  simp only [Layout.get_put]
  rw [observe,ExecMeter.body_eq,(fields a d).1,(fields a d).2]

/-- A funded charge changes the four counter lanes and its private
workspace. Every other pin retains exactly the incoming value. -/
theorem outside (old : Layout 128 m) (work : Layout Width m) (d : Counters) (f g : Frame m)
    (disjoint : ∀ i,work.localPin (old.pin i)=none) (apart : ∀ i,old.localPin (work.pin i)=none)
    (ran : run (body old work d) f=some g) (j : Fin m) (a : old.localPin j=none) (b : work.localPin j=none) : g j=f j := by
  rw [body,seedRun_full _ _ _ _ _ _ disjoint apart,Option.map_eq_some_iff] at ran
  obtain ⟨x,_,rfl⟩ := ran
  simp [Layout.put,a,b]

end RegScript.NanoBase.WalkMeter
