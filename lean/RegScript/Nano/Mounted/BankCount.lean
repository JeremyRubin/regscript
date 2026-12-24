import RegScript.Nano.Bank.Operands
import RegScript.Nano.Bank.Selection
import RegScript.Nano.Mounted.Values
import RegScript.Nano.Storage.WriteBounds

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

namespace RegScript.NanoBase.MountedTrace
open PresentedExecution CandidateProbe OperandFrame TapeRefinement ReleaseControl TapeWalk ControlBranch

private abbrev cs := RawSpend.cells

theorem missingBank (st : ReleaseMachine.State) (dst kind id : Nat) (ord : Option Nat) (age : Option ReleaseControl.BankAge)
    (reg : dst<15) (gone : st.banks[if WalkBank.front kind id then id &&& 0xbf else id]?=none) :
    ReleaseMachine.bankOp ord dst kind id age st=none := by
  let selected := if WalkBank.front kind id then id &&& 0xbf else id
  have bank : ReleaseMachine.bank selected st=none := by simp [ReleaseMachine.bank,selected,gone]
  have count : ReleaseMachine.bankCount selected st=none := by
    change (ReleaseMachine.bank selected st).bind _=none
    rw [bank];rfl
  unfold selected WalkBank.front at count
  simp only [ReleaseMachine.bankOp,reg,guard,if_true,bind,StateT.bind,pure,StateT.pure,
    Option.bind_some,count,Option.bind_none]

private theorem countersKeep (s : PresentedFrame.Shape) (bs cs w : Nat)
    (f g : Frame (PresentedWalk.size s bs cs w)) (r : Fin 15)
    (keep : ∀ j,((PresentedWalk.store s bs cs w).inside ((StoreFrame.store bs cs).register r)).localPin j=none → g j=f j)
    (id : Fin bs) :
    (PresentedWalk.counters s bs cs w).get g=(PresentedWalk.counters s bs cs w).get f := by
  funext j
  apply keep
  change (((PresentedWalk.store s bs cs w).localPin ((PresentedWalk.store s bs cs w).pin ((StoreFrame.counters bs cs).pin j))).bind _)=none
  rw [(PresentedWalk.store s bs cs w).read_pin]
  exact (StoreFrame.counterResult_pin bs cs j) ▸ (StoreFrame.counter_free id cs ⟨j.val,by have := j.isLt;omega⟩).1 r

theorem bankCountBound (bs cs : Nat) (st : ReleaseMachine.State) (fits : StoreFrame.fits bs cs st) : st.banks.length≤bs := by
  simp only [StoreFrame.fits,Bool.and_eq_true,decide_eq_true_eq] at fits
  exact fits.1.1

/-- Execute short or extended COUNT from the actual scanned atom and
retain the recursive frame invariant for the immediately following step. -/
theorem countAtom (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (start : holds i refs os f st)
    (pc len w ifs dst kind id : Nat) (age : Option ReleaseControl.BankAge)
    (tok : reader i pc len refs.length=.atom w (.bank dst kind id age)) (code : WalkBank.family kind=5)
    (normal : WalkBank.front kind id = false)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (MountedSeed.store s extra)) :
    Option.Rel (holds i refs os)
      (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      ((ReleaseMachine.bankOp os.head? dst kind id age st).map Prod.snd) := by
  let work := workspace extra
  let state := MountedSeed.store s extra
  let bytes := (ports s extra).bytes
  let fee := fun n => PresentedWalk.cost s 64 cs work n 0
  obtain ⟨valid,_,_,_,_,_,route⟩ := namedBank i ops defs call refs os f st start pc len w ifs dst kind id age tok
  rw [route,if_neg (by simp [normal]),code]
  let r : Fin 15 := ⟨dst,valid⟩
  let reg := state.inside ((StoreFrame.store 64 cs).register r)
  cases seen : st.banks[id]? with
  | none =>
    rw [WalkBank.use_missing state bytes fee reg 5 pc w _ id f st start.1.values seen,
      missingBank st dst kind id os.head? age valid (by simpa [normal] using seen)]
    exact .none
  | some v =>
    have bounded : id<64 := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp seen).1 (bankCountBound _ _ st start.1.fits)
    let bid : Fin 64 := ⟨id,bounded⟩
    obtain ⟨g,ran,source,rep,keep⟩ := WalkBank.count state bytes fee r bid pc w _ f st v start.1.values seen kind os.head? age code
    rw [ran,source,Option.map_some]
    let val := ReleaseWords.word v.values.length.toUInt32.toNat
    let t := {st with registers := fun a => if a.val=r.val then val else st.registers a}
    have wrote : ReleaseMachine.write r.val val st=some ((),t) := by
      have size : val.length≤520 := by simp [val,ReleaseWords.word,VM.bigEndian]
      simp [ReleaseMachine.write,r,show dst≠15 by omega,valid,size,guard];rfl
    have fit := StoreFrame.after_write_fits 64 cs r.val st t val start.1.fits wrote
    have read {n} (p : Layout n (M s extra)) (off : before p state) : p.get g=p.get f :=
      funext fun j => keep (p.pin j) (by change ((state.localPin (p.pin j)).bind _)=none; rw [off j];rfl)
    have counter := countersKeep s 64 cs work f g r keep bid
    have agePins : (StoreFrame.ageFile 64 cs).get (state.get g)=(StoreFrame.ageFile 64 cs).get (state.get f) := by
      funext j
      apply keep
      change (state.localPin (state.pin _)).bind _=none
      rw [state.read_pin]; exact before_symm _ _ (StoreFrame.age_register 64 cs r) j
    refine .some (dataEffect s extra i refs os f g st t start (start.1.ages.keep agePins) rfl rep fit ?_ start.1.room rfl rfl rfl
      (read _ (PresentedWalk.scanned_store s 64 cs work)) (read _ (PresentedWalk.extension_store s 64 cs work))
      (fun j n fit => read _ (PresentedWalk.controlField_store s 64 cs work j n fit)) (fun slot used => read slot (borrow slot used)))
    rw [counter,start.1.counters]
    have encoded (c : ExecMeter.Counters) : bits (fun j : Fin 128 => (ExecMeter.encode c).getLsbD j.val)=ExecMeter.encode c :=
      BitVec.eq_of_getLsbD_eq fun k h => bits_at _ ⟨k,h⟩
    rw [encoded,ExecMeter.unpack_encode];rfl

end RegScript.NanoBase.MountedTrace
