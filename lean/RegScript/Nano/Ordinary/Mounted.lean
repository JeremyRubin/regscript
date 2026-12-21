import RegScript.Nano.Ordinary.Stage
import RegScript.Nano.Control.RecordLayout

namespace RegScript.NanoBase.OrdinaryFrame
open OperandFrame CandidateProbe

def transfers (op : OrdinaryRow.Op) (l r : OperandFrame.Inputs n cs) (s : Frame n) := do
  let x ← selected l s
  let y ← if OrdinaryRow.binary op then selected r s else pure (constant [],0)
  return (x,y)

def commit (op : OrdinaryRow.Op) (bs cs : Nat) (stack : 0<bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (f : Frame m) (u : Frame (width op)) : Option (Frame m) :=
  let w := writer op bs cs stack store temp
  let meter := embedding store (StoreFrame.counters bs cs)
  let g := temp.put f u
  ((if OrdinaryRow.writes op then evalWrite w else some) g).map
    (fun t => meter.put t ((embedding temp (next op)).get t))

private theorem innerPut (outer : Layout n m) (sub : Layout k n) (f : Frame m) (v : Frame k) :
    (embedding outer sub).put f v=outer.put f (sub.put (outer.get f) v) := Layout.inside_put outer sub f v

private theorem unchanged (store : Layout n m) (temp : Layout w m) (apart : before store temp) (f : Frame m) (u : Frame w) :
    store.get (temp.put f u)=store.get f := by funext i; simp [Layout.get,Layout.put,apart i]

private theorem evalAt (p : OperandFrame.Inputs n cs) (store : Layout n m) (out : Layout TransferWidth m) (f : Frame m) :
    evalSource p store out f=(selected p (store.get f)).map (fun v => out.put f (materialize (store.get f) v)) := rfl

attribute [local irreducible] calculate selected materialize

/-- Run the existing source, circuit, destination and meter instructions
on the same backing store. The result function receives the actual
circuit frame and keeps all scratch bits when publishing the answer. -/
theorem fired (op : OrdinaryRow.Op) (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (f : Frame m) (off : before store temp) :
    let p := ArithmeticCall.args bs cs short
    let s := store.get f
    let meter := (StoreFrame.counters bs cs).get s
    run (body op bs cs short store temp) f=(transfers op p.left p.right s).bind
      (fun pair => (run (calculate op) (prepared op (temp.get f) s pair.1 pair.2 meter)).bind
        (commit op bs cs (by omega) store temp f)) := by
  dsimp only
  let p := ArithmeticCall.args bs cs short
  let s := store.get f
  let meter := (StoreFrame.counters bs cs).get s
  rw [body_eq _ _ _ _ _ _ _ off]
  simp only [steps,transfers,bind,evalAt]
  rw [←show p=ArithmeticCall.args bs cs short from rfl,←show s=store.get f from rfl]
  cases L : selected p.left s with
  | none => simp only [Option.bind_none,Option.map_none]
  | some x =>
    simp only [Option.map_some,Option.bind_some]
    simp only [innerPut,embedding_get,Layout.get_put]
    by_cases pair : OrdinaryRow.binary op=true
    · simp only [pair,if_true]
      simp only [evalAt,innerPut,unchanged store temp off]
      rw [←show s=store.get f from rfl]
      cases R : selected p.right s with
      | none => simp only [Option.map_none,Option.bind_none]
      | some y =>
        simp only [Option.map_some,Option.bind_some,unchanged store temp off,
          Layout.get_put,Layout.put_put,prepared,pair,if_true,pure]
        cases Q : run (calculate op) ((old op).put ((right op).put ((left op).put (temp.get f)
            (materialize s x)) (materialize s y)) meter) with
        | none => simp [s]
        | some u =>
          simp only [Option.bind_some] at *
          simp only [Option.map_some,Option.bind_some,Layout.put_put,commit,innerPut,embedding_get]
          cases (if OrdinaryRow.writes op then evalWrite (writer op bs cs (by omega) store temp) else some) (temp.put f u) <;> rfl
    · simp only [if_neg pair,Option.bind_some,unchanged store temp off,Layout.get_put,Layout.put_put,
        prepared,pure]
      cases Q : run (calculate op) ((old op).put ((left op).put (temp.get f) (materialize s x)) meter) with
      | none => simp [s]
      | some u =>
        simp only [Option.map_some,Option.bind_some,Layout.put_put,commit,innerPut,embedding_get]
        cases (if OrdinaryRow.writes op then evalWrite (writer op bs cs (by omega) store temp) else some) (temp.put f u) <;> rfl

end RegScript.NanoBase.OrdinaryFrame
