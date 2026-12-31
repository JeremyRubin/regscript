import RegScript.Nano.Mounted.Selector
import RegScript.Nano.Ordinary.Counters
import RegScript.Nano.Ordinary.Preserves

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe CursorState OperandFrame PresentedExecution TapeRefinement WalkOrdinary ReleaseMachine

private abbrev cs := RawSpend.cells
private abbrev W (s : PresentedFrame.Shape) (extra : Nat) := PresentedWalk.ordinaryPorts s 64 cs (workspace extra)

private theorem otherState (op : OrdinaryRow.Op) (bs cs : Nat) (stack : 0<bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (OrdinaryFrame.width op) m) (st : ReleaseMachine.State) (g : Frame m) :
    let x := (OrdinaryFrame.observation op bs cs stack store temp st g).2
    x.remaining<2^32 ∧ x.stream=st.stream ∧ x.cache=st.cache ∧ x.curve=st.curve :=
  ⟨UInt32.toNat_lt _,rfl,rfl,rfl⟩

private theorem linkedCounters {n m : Nat} (store : Layout n m) (field : Layout 128 n) (g : Frame m) :
    ExecMeter.unpack (bits ((store.inside field).get g))=ExecMeter.unpack (bits (field.get (store.get g))) := by
  rw [Layout.inside_get]

private theorem lanes (r : Frame 128) (c : ExecMeter.Counters) (eq : ExecMeter.unpack (bits r)=c) :
    r=fun i => (ExecMeter.encode c).getLsbD i.val := by
  have restore (n : BitVec 128) : ExecMeter.encode (ExecMeter.unpack n)=n := by
    unfold ExecMeter.encode ExecMeter.unpack;bv_normalize
  funext i;rw [←eq,restore,bits_at]

theorem stateEffect (s : PresentedFrame.Shape) (extra : Nat) (i : Input s extra) (refs os)
    (f g : Frame (M s extra)) (st t : ReleaseMachine.State) (old : holds i refs os f st)
    (ages : StoreFrame.Ages 64 cs ((MountedSeed.store s extra).get g) t.ages)
    (count : t.ages.length=st.ages.length)
    (rep : StoreHolds (StoreFrame.store 64 cs) ((MountedSeed.store s extra).get g) t)
    (fit : StoreFrame.fits 64 cs t) (meter : (PresentedWalk.counters s 64 cs (workspace extra)).get g=fun j => (ExecMeter.encode (ExecMeter.ofState t)).getLsbD j.val)
    (bound : t.remaining<2^32) (stream : t.stream=st.stream)
    (scanned : (MountedSeed.scan s extra).get g=(MountedSeed.scan s extra).get f)
    (ctx : i.context ((PresentedExecution.extension s cs extra).get g) t.cache t.curve)
    (ctl : ∀ j n (in_ : j+n≤162+8*RoutineDepth.repeatLimit), (PresentedWalk.controlField s 64 cs (workspace extra) j n in_).get g=
      (PresentedWalk.controlField s 64 cs (workspace extra) j n in_).get f)
    (parent : ∀ slot,i.borrowed=some slot → slot.get g=slot.get f) : holds i refs os g t := by
  let w := workspace extra
  have at_ : streamAt s extra g=streamAt s extra f := congrArg (fun v => (bits v).toNat) (ctl 96 64 (by decide))
  have zero := congrFun (ctl 161 1 (by decide)) 0
  change g ((MountedCursor.guardSlot s 64 cs w).pin 0)=f ((MountedCursor.guardSlot s 64 cs w).pin 0) at zero
  rw [MountedCursor.guardPin] at zero
  refine ⟨⟨scanned ▸ old.1.record,rep,fit,meter,bound,at_ ▸ old.1.atStream,?_,ctx,zero.trans old.1.overflow,
    ages,count.trans old.1.count⟩,?_,old.2.2⟩
  · rw [stream,at_];exact old.1.stream
  · apply old.2.1.transfer old.2.2
    · intro slot
      exact ctl (162+8*slot.val) 8 (by have := slot.isLt;omega)
    · intro slot installed; exact parent slot installed

theorem dataEffect (s : PresentedFrame.Shape) (extra : Nat) (i : Input s extra) (refs os)
    (f g : Frame (M s extra)) (st t : ReleaseMachine.State) (old : holds i refs os f st)
    (ages : StoreFrame.Ages 64 cs ((MountedSeed.store s extra).get g) t.ages)
    (count : t.ages.length=st.ages.length)
    (rep : StoreHolds (StoreFrame.store 64 cs) ((MountedSeed.store s extra).get g) t)
    (fit : StoreFrame.fits 64 cs t) (meter : ExecMeter.unpack (bits ((PresentedWalk.counters s 64 cs (workspace extra)).get g))=ExecMeter.ofState t)
    (bound : t.remaining<2^32) (stream : t.stream=st.stream) (cache : t.cache=st.cache) (curve : t.curve=st.curve)
    (scanned : (MountedSeed.scan s extra).get g=(MountedSeed.scan s extra).get f)
    (ext : (PresentedWalk.extension s 64 cs (workspace extra)).get g=(PresentedWalk.extension s 64 cs (workspace extra)).get f)
    (ctl : ∀ j n (in_ : j+n≤162+8*RoutineDepth.repeatLimit), (PresentedWalk.controlField s 64 cs (workspace extra) j n in_).get g=
      (PresentedWalk.controlField s 64 cs (workspace extra) j n in_).get f)
    (parent : ∀ slot,i.borrowed=some slot → slot.get g=slot.get f) : holds i refs os g t := by
  have beyond : (PresentedExecution.extension s cs extra).get g=(PresentedExecution.extension s cs extra).get f :=
    congrArg (fun v => (Product.right _ extra).get v) ext
  apply stateEffect s extra i refs os f g st t old ages count rep fit (lanes _ _ meter) bound stream scanned _ ctl parent
  rw [cache,curve,beyond];exact old.1.context

private theorem preserves_trace (s : PresentedFrame.Shape) (extra : Nat) (i : Input s extra) (refs os)
    (f g : Frame (M s extra)) (st t : ReleaseMachine.State) (old : holds i refs os f st)
    (ages : StoreFrame.Ages 64 cs ((MountedSeed.store s extra).get g) t.ages)
    (count : t.ages.length=st.ages.length)
    (rep : StoreHolds (StoreFrame.store 64 cs) ((MountedSeed.store s extra).get g) t)
    (fit : StoreFrame.fits 64 cs t) (meter : ExecMeter.unpack (bits ((PresentedWalk.counters s 64 cs (workspace extra)).get g))=ExecMeter.ofState t)
    (bound : t.remaining<2^32) (stream : t.stream=st.stream) (cache : t.cache=st.cache) (curve : t.curve=st.curve)
    (other : ∀ j,(W s extra).store.localPin j=none → (W s extra).temp.localPin j=none → g j=f j)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (W s extra).store ∧ before slot (W s extra).temp) :
    holds i refs os g t := by
  let w := workspace extra
  have read {n : Nat} (p : Layout n (M s extra)) (off : before p (W s extra).store) (room : before p (W s extra).temp) : p.get g=p.get f :=
    funext fun j => other _ (off j) (room j)
  have scanned := read (MountedSeed.scan s extra) (PresentedWalk.scanned_store s 64 cs w) (PresentedWalk.scanned_rowWork s 64 cs w)
  have ext := read (PresentedWalk.extension s 64 cs w) (PresentedWalk.extension_store s 64 cs w) (PresentedWalk.extension_rowWork s 64 cs w)
  have ctl (j n : Nat) (in_ : j+n≤162+8*RoutineDepth.repeatLimit) :=
    read (PresentedWalk.controlField s 64 cs w j n in_) (PresentedWalk.controlField_store s 64 cs w j n in_)
      (PresentedWalk.controlField_rowWork s 64 cs w j n in_)
  exact dataEffect s extra i refs os f g st t old ages count rep fit meter bound stream cache curve scanned ext ctl
    (fun slot installed => read slot (borrow slot installed).1 (borrow slot installed).2)

private theorem rowResult (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (op : OrdinaryRow.Op) (h : UInt8) (pc len : Nat)
    (wire : UlebSelect.BytePins (PresentedScan.size s)) (start : holds i refs os f st)
    (current : WalkArithmetic.Ready 64 cs ((W s extra).store.get f) st os.head?)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (W s extra).store ∧ before slot (W s extra).temp) :
    let p : Ports (PresentedScan.size s) (M s extra) 64 cs := {W s extra with wire:=wire}
    let result := ControlBranch.eval (plan p (by decide) (PresentedWalk.store_work s 64 cs (workspace extra)) op h pc len) f
    Option.Rel (holds i refs os) result (result.map fun g =>
      (OrdinaryFrame.observation op 64 cs (by decide) p.store (selected op p.temp) {st with code:=[]} g).2) := by
  dsimp only
  let w := workspace extra
  let p : Ports (PresentedScan.size s) (M s extra) 64 cs := {W s extra with wire:=wire}
  let t := {st with code:=[]}
  have cleared : WalkArithmetic.Ready 64 cs (p.store.get f) t os.head? :=
    ⟨ArithmeticCall.preservedStore current.store t rfl rfl,current.counters,current.ordinal⟩
  have apart := PresentedWalk.scanned_store s 64 cs w
  have free := PresentedWalk.store_work s 64 cs w
  cases ran : ControlBranch.eval (plan p (by decide) free op h pc len) f with
  | none => exact .none
  | some g =>
    have stored := mounted_store p (by decide) apart free op h pc len f g t os.head? cleared start.1.fits ran
    have count := mounted_counters p (by decide) apart free op h pc len f g t os.head? cleared start.1.fits start.1.room ran
    let next := (OrdinaryFrame.observation op 64 cs (by decide) p.store (selected op p.temp) t g).2
    have counters : ExecMeter.unpack (bits ((PresentedWalk.counters s 64 cs w).get g))=ExecMeter.ofState next := by
      exact (linkedCounters p.store (StoreFrame.counters 64 cs) g).trans count
    have obs := otherState op 64 cs (by decide) p.store (selected op p.temp) t g
    exact .some (preserves_trace s extra i refs os f g st next start
      (start.1.ages.keep (preserved_ages p (by decide) apart free op h pc len f g ran)) rfl stored.1 stored.2 counters obs.1 obs.2.1 obs.2.2.1 obs.2.2.2
      (fun j a b => preserved p (by decide) apart free op h pc len f g ran j (.inl a) b) borrow)

/-- Execute a complete mounted raw value instruction under the live
recursive-walk relation. Preserve the directory, bindings, context and
stream alongside the register, bank and meter result from the C model. -/
theorem ordinary (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (host : Host) (op : OrdinaryRow.Op) (h : UInt8) (pc len : Nat) (ops : TapeWalk.Handlers (M s extra))
    (start : holds i refs os f st) (positioned : Positioned (ports s extra) origin pc remaining os f)
    (header : h.toNat/16=11) (width : len=if OrdinaryRow.binary op then 4 else 3)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (W s extra).store ∧ before slot (W s extra).temp)
    (plain : op=.size → octet ((W s extra).source.get f) ((W s extra).wire (pc+2)) ≠ 15) :
    Option.Rel (holds i refs os)
      (ControlBranch.eval ((PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops).policy h (OrdinaryRow.opcode op) pc len) f)
      (sourceOrdinary host os pc h (OrdinaryRow.opcode op::operandBytes (W s extra) op pc f []) st) := by
  let w := workspace extra
  have current := ready i refs os f st start positioned
  rw [←PresentedWalk.sourceValues s 64 cs w (by decide) ops op h pc len f host st os header width current start.1.fits start.1.room plain,
    PresentedWalk.ordinaryRoute _ _ _ _ _ _ _ _ _ _ f plain]
  exact rowResult i refs os f st op h pc len (W s extra).wire start current borrow

/-- A packed VERIFY exposes a single selector to the unary row.
The row has no destination and consumes no policy byte. -/
theorem verifyRow (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (host : Host) (pc offset : Nat) (arg : UInt8) (start : holds i refs os f st)
    (positioned : Positioned (ports s extra) origin pc remaining os f)
    (byte : octet f ((ports s extra).bytes (pc+1))=arg)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (W s extra).store ∧ before slot (W s extra).temp) :
    Option.Rel (holds i refs os)
      (ControlBranch.eval (WalkOrdinary.verify (W s extra) (by decide)
        (PresentedWalk.store_work s 64 cs (workspace extra)) pc 2) f)
      (ReleaseMachine.ordinary host os offset 82 [arg] st) := by
  let wire := fun _ : Nat => (W s extra).wire (pc+1)
  let p : Ports (PresentedScan.size s) (M s extra) 64 cs := {W s extra with wire:=wire}
  let free := PresentedWalk.store_work s 64 cs (workspace extra)
  let apart := PresentedWalk.scanned_store s 64 cs (workspace extra)
  let t := {st with code:=[arg]}
  have current := ready i refs os f st start positioned
  have loaded : WalkArithmetic.Ready 64 cs (p.store.get f) t os.head? :=
    ⟨ArithmeticCall.preservedStore current.store t rfl rfl,current.counters,current.ordinal⟩
  have code : t.code=operandBytes p .verify 0 f [] := congrArg (fun b => [b]) byte.symm
  have step := WalkOrdinary.mounted p (by decide) apart free .verify 0 0 3 f host t os [] loaded
    start.1.fits start.1.room code (fun h => nomatch h)
  rw [if_pos (by decide)] at step
  change Option.Rel _ (ControlBranch.eval (plan p (by decide) free .verify 0 0 3) f)
    (FramedPolicy.finish (runArm false host os (OrdinaryRow.opcode .verify) ((0:UInt8).toNat%16) (OrdinaryRow.arm .verify) t))
  rw [←step,FramedPolicy.completed _ _ (fun _ => rfl)]
  exact rowResult i refs os f st .verify 0 0 3 wire start current borrow

end RegScript.NanoBase.MountedTrace
