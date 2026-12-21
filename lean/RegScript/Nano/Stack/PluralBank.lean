import RegScript.Nano.Segments.SegmentCopies
import RegScript.Nano.Storage.TrimStore
import RegScript.Nano.Hashing.HashWorkspace

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open OperandFrame CandidateProbe ControlBranch TapeRefinement PresentedExecution ReleaseMachine WalkSegments

private abbrev cs := RawSpend.cells
private theorem capacity : cs<2^64 := by decide
set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells hashArea

private theorem sliceRows (state : Layout (StoreFrame.size bs cells) m) (id : Fin bs) (xs : Bank) (remove : Nat)
    (f : Frame m) (st : ReleaseMachine.State) (held : StoreHolds (StoreFrame.store bs cells) (state.get f) st)
    (fits : StoreFrame.fits bs cells st) (seen : st.banks[id.val]?=some xs) (enough : remove≤xs.values.length) :
    Rows state (StoreFrame.bank id cells) f (xs.values.drop (xs.values.length-remove)) := by
  let parts := xs.values.drop (xs.values.length-remove)
  have count : parts.length=remove := by simp [parts];omega
  intro i inside
  change i.val<parts.length at inside
  have used : i.val<xs.values.length := by omega
  have shape : parts.reverse=xs.values.reverse.take remove := by simp [parts,List.reverse_drop,show xs.values.length-(xs.values.length-remove)=remove by omega]
  have real : parts.reverse[i.val]'(by simpa using inside)=xs.values.reverse[i.val]'(by simpa using used) := by
    simp only [shape,List.getElem_take]
  refine ⟨(held.occupied id xs seen i).trans (by simp [used]),?_,?_⟩
  · exact (held.value id xs seen i used).trans real.symm
  · rw [real]
    exact rowBounds bs cells id.val st fits xs seen _ (List.mem_reverse.mp (List.getElem_mem _))

theorem pluralBank (i : Input s extra) (regions : BorrowedRegions i) (refs os)
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (held : holds i refs os f st)
    (pos : Positioned (ports s extra) origin pc len os f) (region : Layout Buffer WalkHashOps.width)
    (initialBytes : Bytes) (cap remove : Nat) (v : Bank) (present : st.banks[0]?=some v)
    (positive : 0<remove) (take_ : remove≤v.values.length) (limit : cap≤1024) (prefixFits : initialBytes.length≤cap)
    (next : Nat → Plan (M s extra)) :
    let state := MountedSeed.store s extra
    let buf := (hashArea s extra).inside region
    let id : Fin 64 := 0
    let b := StoreFrame.bank id cs
    let parts := v.values.drop (v.values.length-remove)
    let all := initialBytes++parts.flatten
    let pop := fun used => (trimPlan state b v.values.length remove).seq (next used)
    Encoded buf f initialBytes →
    if all.length≤cap then ∃ g,eval (takeRows state b buf cap pop remove initialBytes.length) f=eval (next all.length) g ∧
      Encoded buf g all ∧ holds i refs os g (trimmed 0 v remove st) ∧ Positioned (ports s extra) origin pc len os g ∧
      ∀ j,buf.localPin j=none → StoreFrame.unrelated ((StoreFrame.store 64 cs).embed state) id j → g j=f j
    else eval (takeRows state b buf cap pop remove initialBytes.length) f=none := by
  dsimp only
  intro encoded
  let state := MountedSeed.store s extra
  let buf := (hashArea s extra).inside region
  let id : Fin 64 := 0
  let b := StoreFrame.bank id cs
  let parts := v.values.drop (v.values.length-remove)
  let all := initialBytes++parts.flatten
  let pop := fun used => (trimPlan state b v.values.length remove).seq (next used)
  have before_ := outside_embedding (hashArea s extra) region state (hashStore s extra)
  have count : parts.length=remove := by simp [parts];omega
  have bankRoom := held.1.values.room id v present
  have room : v.values.length≤RawSpend.cells := Nat.le_trans bankRoom.1 bankRoom.2.2.1
  have copy := takeList state b buf before_ cap limit pop parts (by omega) initialBytes prefixFits f encoded
    (sliceRows state id v remove f st held.1.values held.1.fits present take_)
  rw [count] at copy
  by_cases fit : all.length≤cap
  · rw [if_pos fit] at copy ⊢
    obtain ⟨work,ran,saved,same⟩ := copy
    have preserved := hashState i regions refs os f work st held (fun j off => same _ (by simp [buf,Layout.inside,off]))
    obtain ⟨g,removed,rep,keep⟩ := trimStore state id st v remove positive take_ work preserved.1.values present (Nat.lt_of_le_of_lt room capacity)
    refine ⟨g,?_,?_,?_,?_,fun j off free => (keep j free).trans (same j off)⟩
    · rw [ran]
      change (eval (trimPlan state b v.values.length remove) work).bind _ = _
      rw [←correct,trimPlan_eq,removed]
      rfl
    · have stable : buf.get g=buf.get work := funext fun j => keep _ (StoreFrame.stable_outside (StoreFrame.store 64 cs) state (by decide) (state.inside ((StoreFrame.store 64 cs).register 0))
        (fun _ => state.pin (StoreFrame.ordinalPresent 64 cs)) _ (before_symm state buf before_ j))
      intro j hj k;change (byte j k).read (buf.get g)=_;rw [stable];exact saved j hj k
    · exact bankChange i refs os work g st st.registers (trimmed id.val v remove st).banks id preserved regions.store rep
        (trimFits 64 cs id.val st v present remove preserved.1.fits) keep
    · let p := ports s extra
      let w := workspace extra
      have outside {n} (l : Layout n (M s extra)) (off : before l (PresentedWalk.extension s 64 cs w))
          (away : before l state) : l.get g=l.get f := by
        have clean := outside_embedding (hashArea s extra) region l (hashOutside s extra l off)
        funext j
        exact (keep _ (StoreFrame.stable_outside (StoreFrame.store 64 cs) state (by decide) (state.inside ((StoreFrame.store 64 cs).register 0))
          (fun _ => state.pin (StoreFrame.ordinalPresent 64 cs)) _ (away j))).trans (same _ (clean j))
      have ctl (j n) (b_ : j+n≤162+8*RoutineDepth.repeatLimit) := outside (PresentedWalk.controlField s 64 cs w j n b_)
        (PresentedWalk.controlField_extension s 64 cs w j n b_) (PresentedWalk.controlField_store s 64 cs w j n b_)
      have metadata (j : Fin (StoreFrame.size 64 cs)) (free : StoreFrame.unrelated (StoreFrame.store 64 cs) id j) : g (state.pin j)=f (state.pin j) :=
        (keep _ (StoreFrame.stable_pin state (by decide) (state.inside ((StoreFrame.store 64 cs).register 0)) (fun _ => state.pin (StoreFrame.ordinalPresent 64 cs)) j free)).trans (same _ (before_ j))
      have ord : p.ordinal.get g=p.ordinal.get f := by
        funext j
        change g (state.pin ((StoreFrame.ordinalLayout 64 cs).pin j))=f (state.pin ((StoreFrame.ordinalLayout 64 cs).pin j))
        exact metadata _ (StoreFrame.ordinal_free id cs j)
      have flag : g p.ordinalPresent=f p.ordinalPresent := by
        change g (state.pin (StoreFrame.ordinalPresent 64 cs))=f (state.pin (StoreFrame.ordinalPresent 64 cs))
        exact metadata _ (StoreFrame.ordinal_flag_free id cs)
      exact ⟨(ctl 64 32 (by decide)).trans pos.base,(ctl 0 32 (by decide)).trans pos.cursor,(ctl 32 32 (by decide)).trans pos.endPos,
        by change (if g p.ordinalPresent then some (bits (p.ordinal.get g)).toNat else none)=_;rw [ord,flag];exact pos.ordinal⟩
  · rw [if_neg fit] at copy ⊢;exact copy

end RegScript.NanoBase.MountedTrace
