import RegScript.NanoExecMeter
import RegScript.NanoRecordLayout
import RegScript.NanoWiring

namespace RegScript.NanoBase.WalkMeter
open ExecMeter

private def seedRun (old : Layout k m) (work : Layout n m) (field : Layout k n) (seed : Frame n) (code : Body n) : Body m :=
  ((work.link (Product.constant seed)).seq
    (old.load (work.inside field) (fun i => .pin i) (List.finRange k))).seq
    ((work.link code).seq ((work.inside field).load old (fun i => .pin i) (List.finRange k)))

private theorem seedRun_eq (old : Layout k m) (work : Layout n m) (field : Layout k n)
    (seed : Frame n) (code : Body n) (f : Frame m)
    (disjoint : ∀ i, work.localPin (old.pin i)=none) (apart : ∀ i, old.localPin (work.pin i)=none) :
    (run (seedRun old work field seed code) f).map old.get =
      (run code (field.put seed (old.get f))).map field.get := by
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
  change (((run _ f).bind (fun x => (run (work.link code) x).bind _))).map old.get=_
  rw [reset,Option.bind_some,Layout.link_eq,Layout.get_put]
  change (((run code actual).map _).bind _).map old.get = (run code actual).map field.get
  cases run code actual with
  | none => rfl
  | some x =>
    simp only [Option.map_some,Option.bind_some,Layout.put_put,copy,Layout.get_put]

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
  rw [body,seedRun_eq _ _ _ _ _ _ disjoint apart,stored,initial_counter,observe,ExecMeter.body_eq,
    (fields a d).1,(fields a d).2]

end RegScript.NanoBase.WalkMeter
