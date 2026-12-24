import RegScript.Nano.Mounted.Batch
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
attribute [local irreducible] MeteredCall.Size PresentedScan.size StoreFrame.size

theorem rowUpdate (i : Input s extra) (main : i.borrowed=none) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (h : holds i refs os f st) (dst : Fin 15) (row : Frame Width) (fit : (BankProgram.decodeRow 520 row).length≤520) :
    let state := MountedSeed.store s extra
    holds i refs os ((state.inside ((StoreFrame.store 64 cs).register dst)).put f row)
      {st with registers := fun k => if k.val=dst.val then BankProgram.decodeRow 520 row else st.registers k} := by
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
  have ages : StoreFrame.Ages 64 cs (state.get g) t.ages := by
    apply h.1.ages.keep
    simp only [g,reg,Layout.inside_put,Layout.get_put]
    funext j
    have away := before_symm _ _ (StoreFrame.age_register 64 cs dst) j
    simp only [Layout.get,Layout.put,r,away,state]
  exact stateEffect s extra i refs os f g st t h ages rfl values (StoreFrame.after_write_fits 64 cs dst.val st t v h.1.fits wrote)
    (counter.trans h.1.counters) h.1.room rfl (get _ (PresentedWalk.scanned_store s 64 cs w)) (ext ▸ h.1.context)
    (fun j k room => get _ (PresentedWalk.controlField_store s 64 cs w j k room))
    (by intro slot used;rw [main] at used;contradiction)

private theorem debited (host : Host) (d : ReleaseControl.Directory) (invoke : ReleaseControl.Invoke ReleaseMachine.State) (os : List Nat) (ifs : Nat)
    (fuel dispatched : Nat) (st : ReleaseMachine.State) (small : dispatched≤1) :
    WalkBatch.debit (ReleaseControl.callEffects (MountedRelease.effects host d) invoke os ifs) fuel dispatched st=WalkMeter.chargeState st fuel dispatched := by
  change ((ReleaseMachine.debit fuel st).map Prod.snd).map (fun paid => if dispatched=0 then paid else {paid with dispatched:=paid.dispatched+1})=_
  by_cases funds : fuel≤st.remaining
  · by_cases count : dispatched=0 <;> simp [ReleaseMachine.debit,WalkMeter.chargeState,WalkMeter.paid,funds,count] <;> omega
  · simp [ReleaseMachine.debit,WalkMeter.chargeState,funds]

private theorem refineRun {x : Option α} {y : Option β} (ok : Option.Rel r x y) (more : ∀ a b,x=some a → r a b → q a b) : Option.Rel q x y := by
  cases ok with | none => exact .none | some h => exact .some (more _ _ rfl h)

theorem bill (i : Input s extra) (main : i.borrowed=none) (host : Host) (invoke : ReleaseControl.Invoke ReleaseMachine.State)
    (refs os) (ifs : Nat) (f : Frame (M s extra)) (st : ReleaseMachine.State) (fuel dispatched : Nat) (h : holds i refs os f st)
    (limit : fuel<2^32) (count : dispatched≤1) :
    let p := batchPorts s extra
    Option.Rel (fun g t => holds i refs os g t ∧
      ∀ c:BankCell 64 cs,(c.row p).get g=(c.row p).get f) (run (PresentedWalk.cost s 64 cs (workspace extra) fuel dispatched) f)
      (WalkBatch.debit (ReleaseControl.callEffects (MountedRelease.effects host i.directory) invoke os ifs) fuel dispatched st) := by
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

theorem batchPeek (st : ReleaseMachine.State) (id age : Nat) :
    (ReleaseMachine.peek id age st).map Prod.fst=(st.banks[id]?).bind (fun b => BankStorage.peek b.values age) := by
  cases found : st.banks[id]? with
  | none => simp [ReleaseMachine.peek,ReleaseMachine.bank,bind,StateT.bind,found]
  | some b =>
    simp only [ReleaseMachine.peek,ReleaseMachine.bank,bind,StateT.bind,found,Option.bind_some,show (pure (b,st) : Option (Bank × ReleaseMachine.State)) = some (b,st) from rfl,getLift]
    change ((BankStorage.peek b.values age).map (fun v => (v,st))).map Prod.fst=_
    cases BankStorage.peek b.values age <;> rfl

/-- Restore a subset of registers. The induction changes only the register
function, preserving the result's banks, billing and cursor movements. -/
private theorem restoreRows (i : Input s extra) (main : i.borrowed=none)
    (refs os) (f g : Frame (M s extra)) (saved result : ReleaseMachine.State)
    (old : holds i refs os f saved) (done : holds i refs os g result) (v : Nat) (rows : List (Fin 15)) :
    holds i refs os (copied (reg (batchPorts s extra)) (fun r => v.testBit r.val) f g rows)
      {result with registers := fun r => if v.testBit r.val ∨ r∉rows then result.registers r else saved.registers r} := by
  induction rows with
  | nil => simpa [copied] using done
  | cons r rows ih =>
    rw [copied]
    split
    · rename_i keep
      have same : (fun j : Fin 15 => if v.testBit j.val ∨ j∉r::rows then result.registers j else saved.registers j) =
          (fun j => if v.testBit j.val ∨ j∉rows then result.registers j else saved.registers j) := by
        funext j
        by_cases eq : j=r
        · subst j;simp [keep]
        · simp [eq]
      rw [same]
      exact ih
    · rename_i take
      let row := (reg (batchPorts s extra) r).get f
      have dec : BankProgram.decodeRow 520 row=saved.registers r := old.1.values.reg r
      have fit : (BankProgram.decodeRow 520 row).length≤520 := by
        rw [dec]
        have ok := old.1.fits
        simp only [StoreFrame.fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_const] at ok
        exact ok.1.2 r
      have changed := rowUpdate i main refs os _ _ ih r row fit
      rw [dec] at changed
      have same : (fun j : Fin 15 => if v.testBit j.val ∨ j∉r::rows then result.registers j else saved.registers j) =
          (fun j => if j.val=r.val then saved.registers r else
            if v.testBit j.val ∨ j∉rows then result.registers j else saved.registers j) := by
        funext j
        by_cases eq : j=r
        · subst j;simp [take]
        · have ne : j.val≠r.val := fun e => eq (Fin.ext e)
          simp [ne,eq]
      rw [same]
      simp only [row,reg,batchPorts,PresentedWalk.batchPorts,MountedSeed.store] at changed ⊢
      exact changed

theorem restoreResults (i : Input s extra) (main : i.borrowed=none) (host : Host)
    (refs os) (f : Frame (M s extra)) (saved : ReleaseMachine.State)
    (old : holds i refs os f saved) (rows : CallRows i f)
    (j : Fin 255) (v : Nat) (lookup : i.directory.returns[j.val]?=some v)
    (g : Frame (M s extra)) (result : ReleaseMachine.State) (done : holds i refs os g result) :
    holds i refs os (copied (reg (batchPorts s extra)) (f ∘ mask (batchPorts s extra) j) f g (List.finRange _))
      ((MountedRelease.effects host i.directory).restore v saved result) := by
  rw [rows.mask j v lookup]
  have restored := restoreRows i main refs os f g saved result old done v (List.finRange _)
  simp only [List.mem_finRange,not_true_eq_false,or_false] at restored
  exact restored

end RegScript.NanoBase.MountedTrace
