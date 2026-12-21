import RegScript.Nano.Segments.GatherAll
import RegScript.Nano.Control.AtomBytes

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution TapeRefinement ControlBranch ReleaseMachine WalkSegments

theorem gatherCount (i : Input s extra) (regions : BorrowedRegions i) (refs os) (o pc len : Nat) (cap : Nat) (limit : cap≤1024)
    (next : Next (M s extra)) (finish_ : List Bytes → ReleaseMachine.State → Option α) (rel : Frame (M s extra) → α → Prop)
    (count : UInt8) (tags : Bytes) (at_ : Nat) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (wire : GatherBytes i refs os at_ (count::tags)) (code : st.code=count::tags) (size : count.toNat=tags.length)
    (held : holds i refs os f st) (pos : Positioned (ports s extra) o pc len os f)
    (done_ : ∀ g qs (t : ReleaseMachine.State),t.code=[] → holds i refs os g t → Positioned (ports s extra) o pc len os g →
      WalkHashOps.Prefix (hashArea s extra) g qs.flatten → HashRows (hashArea s extra) f g → qs.flatten.length≤cap → qs.length≤64 →
      Option.Rel rel (eval (next qs.flatten.length qs.length) g) (finish_ qs t)) :
    let w := hashArea s extra
    Option.Rel rel (eval (WalkSegments.plan (MountedSeed.store s extra) ((WalkHashOps.data w).inside WalkHashOps.temp) ((WalkHashOps.data w).inside WalkHashOps.buffer) (by decide)
      (ports s extra).bytes (PresentedWalk.fee s 64 RawSpend.cells (workspace extra)) at_ (at_+1+tags.length) cap next) f)
      ((limited os.head? cap st).bind fun q => finish_ q.1 q.2) := by
  by_cases room : tags.length≤64
  · exact gatherAll i regions refs os o pc len cap limit next finish_ rel count tags at_ f st wire code size room held pos done_
  · have read := wire f st held 0 (by simp)
    rw [Nat.add_zero] at read
    have byte : TapeInvocation.readWord f ((ports s extra).bytes at_)=count.toNat := congrArg UInt8.toNat read
    have head : codeByte st=some (count,{st with code:=tags}) := by simp [codeByte,code]
    have no : ¬count.toNat≤64 := by omega
    have bail : limited os.head? cap st=none := by
      simp only [limited,segments_read,bind,StateT.bind,head,Option.bind_some,guard,if_neg no];rfl
    intro w
    rw [bail,Option.bind_none]
    change Option.Rel rel (if TapeInvocation.readWord f ((ports s extra).bytes at_)≤64 then _ else none) none
    rw [byte,if_neg no];exact .none

theorem gatherBytes (i : Input s extra) (refs os) (h : UInt8) (argsBefore : Bytes) (count : UInt8) (tags : Bytes)
    (pc len w : Nat) (token : reader i pc len refs.length=.atom w (.ordinary h (argsBefore++count::tags))) :
    GatherBytes i refs os (pc+1+argsBefore.length) (count::tags) := by
  intro f t held k ok
  have kFit : k<1+tags.length := by simpa [Nat.add_comm] using ok
  have wire := (ordinaryPins i refs os f t held token).2 (1+argsBefore.length+k) (by simp;omega)
  let j := 1+argsBefore.length+k
  have idx : j<(h::(argsBefore++count::tags)).length := by dsimp [j];simp;omega
  have pick : (h::(argsBefore++count::tags))[j]?=(count::tags)[k]? := by
    rw [show j=(argsBefore.length+k)+1 by dsimp [j];omega,List.getElem?_cons_succ,List.getElem?_append_right (by omega)]
    simp
  rw [List.getElem?_eq_getElem idx,List.getElem?_eq_getElem ok] at pick
  simpa only [j,Nat.add_assoc] using wire.trans (Option.some.inj pick)

end RegScript.NanoBase.MountedTrace
