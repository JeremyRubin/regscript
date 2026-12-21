import RegScript.Nano.Batch.Scope
import RegScript.Nano.Batch.Regions
import RegScript.Nano.Mounted.Values
import RegScript.Nano.Storage.StoreRegister
import RegScript.Nano.Storage.WriteBounds

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option allowUnsafeReducibility true
namespace RegScript.NanoBase.MountedTrace
open OperandFrame PresentedExecution TapeWalk ControlBranch ReleaseMachine WalkBatch CandidateProbe

private abbrev cs := RawSpend.cells
abbrev batchPorts (s : PresentedFrame.Shape) (extra : Nat) := PresentedWalk.batchPorts s 64 cs (workspace extra)

def batchEffects (host : Host) (d : ReleaseControl.Directory) (routines : List ReleaseControl.Routine) (os : List Nat) (ifs : Nat) :
    ReleaseBatch.Effects ReleaseMachine.State :=
  let e := MountedRelease.effects host d
  ⟨e.debit,e.peek,e.write,e.dispatch,fun id ord => ReleaseControl.invoke e routines (ord::os) ifs id⟩

attribute [local irreducible] MeteredCall.Size PresentedScan.size StoreFrame.size

private theorem localFrame (i : Input s extra) (main : i.borrowed=none) (refs os) (f g : Frame (M s extra)) (st : ReleaseMachine.State)
    (h : holds i refs os f st) (same : ∀ j,(batchPorts s extra).scratch.localPin j=none → g j=f j) : holds i refs os g st := by
  let w := workspace extra
  let b := batchPorts s extra
  have get {l} (p : Layout l (M s extra)) (keep : before p b.scratch) : p.get g=p.get f :=
    funext fun j => same _ (keep j)
  have vals := get (MountedSeed.store s extra) (WalkBatch.storeFree s 64 cs w)
  have count := congrArg (StoreFrame.counters 64 cs).get vals
  have meters : (PresentedWalk.counters s 64 cs w).get g=(PresentedWalk.counters s 64 cs w).get f := count
  have ext := congrArg (fun v => (Product.right _ extra).get v)
    (get (PresentedWalk.extension s 64 cs w) (before_symm _ _ (WalkBatch.extensionFree s 64 cs w)))
  have external : (PresentedExecution.extension s cs extra).get g=(PresentedExecution.extension s cs extra).get f := ext
  apply stateEffect s extra i refs os f g st st h (by rw [vals];exact h.1.values) h.1.fits (meters.trans h.1.counters) h.1.room rfl
    (get _ (WalkBatch.mountedOutside s 64 cs w)) (by rw [external];exact h.1.context)
    (fun j k bound => get _ (WalkBatch.fieldFree s 64 cs w j k bound))
  intro slot used;rw [main] at used;contradiction

private theorem rowWrite (i : Input s extra) (main : i.borrowed=none) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (h : holds i refs os f st) (dst : Fin 15) (row : Frame Width) (fit : (BankProgram.decodeRow 520 row).length≤520) :
    let state := MountedSeed.store s extra
    Option.Rel (holds i refs os) (some ((state.inside ((StoreFrame.store 64 cs).register dst)).put f row))
      ((ReleaseMachine.write dst.val (BankProgram.decodeRow 520 row) st).map Prod.snd) := by
  let w := workspace extra
  let state := MountedSeed.store s extra
  let r := (StoreFrame.store 64 cs).register dst
  let reg := state.inside r
  let g := reg.put f row
  let v := BankProgram.decodeRow 520 row
  let t := {st with registers := fun k => if k.val=dst.val then v else st.registers k}
  have size := dst.isLt
  have wrote : ReleaseMachine.write dst.val v st=some ((),t) := by
    simp [ReleaseMachine.write,show dst.val≠15 by omega,size,fit,v,guard,t];rfl
  have values : StoreHolds (StoreFrame.store 64 cs) (state.get g) t := by
    simp only [g,reg,Layout.inside_put,Layout.get_put]
    exact StoreFrame.after_register 64 cs _ st h.1.values dst row
  have get {k} (p : Layout k (M s extra)) (free : before p state) : p.get g=p.get f := by
    funext j;simp only [Layout.get,g,reg,Layout.put,show (state.inside r).localPin (p.pin j)=none from outside_embedding state r p free j]
  have counter : (PresentedWalk.counters s 64 cs w).get g=(PresentedWalk.counters s 64 cs w).get f := by
    funext j
    have local_ := (StoreFrame.counter_free (0:Fin 64) cs ⟨j.val,by have := j.isLt;omega⟩).1 dst
    rw [StoreFrame.counterResult_pin] at local_
    have away : reg.localPin (state.pin ((StoreFrame.counters 64 cs).pin j))=none := by
      change ((state.localPin (state.pin _)).bind r.localPin)=none
      rw [state.read_pin];exact local_
    change reg.put f row (state.pin ((StoreFrame.counters 64 cs).pin j))=_
    simp only [Layout.put,away];rfl
  have ext := congrArg (fun z => (Product.right _ extra).get z) (get _ (PresentedWalk.extension_store s 64 cs w))
  change Option.Rel _ (some g) ((ReleaseMachine.write dst.val v st).map Prod.snd)
  rw [wrote,Option.map_some]
  apply Option.Rel.some (stateEffect s extra i refs os f g st t h values (StoreFrame.after_write_fits 64 cs dst.val st t v h.1.fits wrote)
    (counter.trans h.1.counters) h.1.room rfl (get _ (PresentedWalk.scanned_store s 64 cs w)) (ext ▸ h.1.context)
    (fun j k room => get _ (PresentedWalk.controlField_store s 64 cs w j k room)) _)
  intro slot used;rw [main] at used;contradiction

private theorem debited (host : Host) (d : ReleaseControl.Directory) (routines : List ReleaseControl.Routine) (os : List Nat) (ifs : Nat)
    (fuel dispatched : Nat) (st : ReleaseMachine.State) (small : dispatched≤1) :
    WalkBatch.debit (batchEffects host d routines os ifs) fuel dispatched st=WalkMeter.chargeState st fuel dispatched := by
  change ((ReleaseMachine.debit fuel st).map Prod.snd).map (fun paid => if dispatched=0 then paid else {paid with dispatched:=paid.dispatched+1})=_
  by_cases funds : fuel≤st.remaining
  · by_cases count : dispatched=0 <;> simp [ReleaseMachine.debit,WalkMeter.chargeState,WalkMeter.paid,funds,count] <;> omega
  · simp [ReleaseMachine.debit,WalkMeter.chargeState,funds]

private theorem refineRun {x : Option α} {y : Option β} (ok : Option.Rel r x y) (more : ∀ a b,x=some a → r a b → q a b) : Option.Rel q x y := by
  cases ok with | none => exact .none | some h => exact .some (more _ _ rfl h)

private theorem bill (i : Input s extra) (main : i.borrowed=none) (host : Host) (routines : List ReleaseControl.Routine)
    (refs os) (ifs : Nat) (f : Frame (M s extra)) (st : ReleaseMachine.State) (fuel dispatched : Nat) (h : holds i refs os f st)
    (limit : fuel<2^32) (count : dispatched≤1) :
    let p := batchPorts s extra
    Option.Rel (fun g t => holds i refs os g t ∧ (∀ r:WalkBatch.Register,r.read p g=r.read p f) ∧
      ∀ c:BankCell 64 cs,(c.row p).get g=(c.row p).get f) (run (PresentedWalk.cost s 64 cs (workspace extra) fuel dispatched) f)
      (WalkBatch.debit (batchEffects host i.directory routines os ifs) fuel dispatched st) := by
  let p := batchPorts s extra
  let w := workspace extra
  have safe : BorrowedSafe i := by intro cell used;rw [main] at used;contradiction
  have charged := charge i safe refs os f st h fuel dispatched limit
  have body : run (PresentedWalk.cost s 64 cs w fuel dispatched) f=eval (PresentedWalk.costPlan s 64 cs w fuel dispatched) f :=
    correct (PresentedWalk.costPlan s 64 cs w fuel dispatched) f
  dsimp only;rw [body,debited _ _ _ _ _ _ _ _ count]
  apply refineRun charged
  intro g t ran result
  have fixed := MeterViews.stable s 64 cs w fuel dispatched f g ran
  exact ⟨result.1,WalkBatch.meterViews s 64 cs w f g fixed⟩

private theorem getLift (x : Option α) (st : ReleaseMachine.State) : (liftM x : Op α) st=x.map (fun v => (v,st)) := by cases x <;> rfl

private theorem peek (st : ReleaseMachine.State) (id age : Nat) :
    (ReleaseMachine.peek id age st).map Prod.fst=(st.banks[id]?).bind (fun b => BankStorage.peek b.values age) := by
  cases found : st.banks[id]? with
  | none => simp [ReleaseMachine.peek,ReleaseMachine.bank,bind,StateT.bind,found]
  | some b =>
    simp only [ReleaseMachine.peek,ReleaseMachine.bank,bind,StateT.bind,found,Option.bind_some,show (pure (b,st) : Option (Bank × ReleaseMachine.State)) = some (b,st) from rfl,getLift]
    change ((BankStorage.peek b.values age).map (fun v => (v,st))).map Prod.fst=_
    cases BankStorage.peek b.values age <;> rfl

private theorem mapLeft {x : Option α} {y : Option β} (h : Option.Rel r x y) (after : α → γ)
    (effect : ∀ a b,r a b → q (after a) b) : Option.Rel q (x.map after) y := by
  cases h with | none => exact .none | some good => exact .some (effect _ _ good)

private theorem grid : cs≤2^32 := by decide

attribute [local irreducible] RawSpend.cells PresentedFrame.size

theorem batchRuntime (i : Input s extra) (main : i.borrowed=none) (routines : List ReleaseControl.Routine)
    (host : Host) (ops : Arms (M s extra)) (refs os) (ifs : Nat) (bound : i.directory.routines.length≤255)
    (invoke : ∀ f st id ord,holds i refs os f st → id<i.directory.routines.length →
      WalkBatch.Register.ordinal.read (batchPorts s extra) f=ord →
      Option.Rel (holds i refs os)
        (eval (TapeWalk.invoke (ports s extra) ops (.index (visitOrdinal (batchPorts s extra).scratch)::refs) ifs id) f)
        (ReleaseControl.invoke (MountedRelease.effects host i.directory) routines (ord::os) ifs id st)) :
    Runtime (batchPorts s extra) (PresentedWalk.cost s 64 cs (workspace extra))
      (scopedCall (batchPorts s extra) (fun id slot => TapeWalk.invoke (ports s extra) ops (.index slot::refs) ifs id)) (batchEffects host i.directory routines os ifs)
      (holds i refs os) i.directory.routines.length := by
  constructor
  · exact bound
  · exact WalkBatch.mountedOutside s 64 cs (workspace extra)
  · exact PresentedWalk.scanned_store s 64 cs (workspace extra)
  · exact WalkBatch.storeFree s 64 cs (workspace extra)
  · exact fun f g st h free => localFrame i main refs os f g st h free
  · exact fun f st fuel dispatched h small one => bill i main host routines refs os ifs f st fuel dispatched h small one
  · intro f st dst row h fit
    have good := rowWrite i main refs os f st h dst row fit
    simp only [MountedSeed.store] at good
    simp only [batchPorts,PresentedWalk.batchPorts,batchEffects,MountedRelease.effects,ReleaseInterpreter.effects]
    exact good
  · intro f st id age h
    have represented := h.1.values
    simp only [MountedSeed.store] at represented
    have data : StoreHolds (StoreFrame.store 64 cs) ((batchPorts s extra).state.get f) st := by
      simp only [batchPorts,PresentedWalk.batchPorts];exact represented
    rw [cellAt_peek (batchPorts s extra) f st id age grid data h.1.fits]
    simp only [batchEffects,MountedRelease.effects,ReleaseInterpreter.effects]
    by_cases pos : 0≤age <;> simp only [pos,if_true,if_false] <;> first | rfl | exact (peek st id age.toNat).symm
  · intro f st id ord h live numbered
    let p := batchPorts s extra
    have entered := invoke f st id ord h live numbered
    rw [scopedCall_eq]
    apply mapLeft entered
    intro g t related
    refine ⟨localFrame i main refs os g _ t related ?_,?_⟩
    · intro j off
      have free : (controls p).localPin j=none := by change (p.scratch.localPin j).bind _=none;rw [off];rfl
      change (controls p).put g ((controls p).get f) j=g j
      simp only [Layout.put,free]
    · intro r
      apply congrArg (fun v => (bits v).toNat)
      change ((r.slot p).get ((controls p).put g ((controls p).get f)))=(r.slot p).get f
      simp only [Register.slot,Layout.inside_get,Layout.get_put]

end RegScript.NanoBase.MountedTrace
