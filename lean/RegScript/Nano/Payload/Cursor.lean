import RegScript.Nano.Mounted.Row
import RegScript.Nano.Original.Admission
import RegScript.Nano.Presented.Pins

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace RegScript.NanoBase.PresentedScan

/-- A funded envelope retains the exact first witness item. The physical
witness cap also bounds every cursor written while consuming this item. -/
theorem fundedStream (script stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) (v : Funded)
    (ok : fundedInput script stream item control annex ticks=some v) :
    v.layout.1.stream=stream ∧ stream.length<2^64 := by
  obtain ⟨r,arrived,paid⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp paid
  change (do let e ← CompiledEnvelope.frame FourHWire.decode script stream item control annex
             let (p,k) ← DirectoryPosition.parse (e.program.map UInt8.toFin)
             pure (e,p,k))=some r at arrived
  simp only [bind,Option.bind_eq_some_iff] at arrived
  obtain ⟨e,framed,⟨p,k⟩,_,out⟩ := arrived
  cases Option.some.inj out
  rw [CompiledEnvelope.frame_eq] at framed
  simp only [bind,Option.bind_eq_some_iff] at framed
  obtain ⟨_,guarded,_,_,_,_,finished⟩ := framed
  unfold guard at guarded
  split at guarded <;> try contradiction
  rename_i valid
  obtain ⟨_,limit,_⟩ := valid
  change Host.witnessSize ([stream,item,control]++annex.toList)≤Compute.blockLimit at limit
  have inside : stream.length≤Host.witnessSize ([stream,item,control]++annex.toList) := by
    simp only [Host.witnessSize,List.cons_append,List.map_cons,List.sum_cons];omega
  cases Option.some.inj finished
  exact ⟨rfl,Nat.lt_of_le_of_lt (Nat.le_trans inside limit) (by decide)⟩

end RegScript.NanoBase.PresentedScan

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution CursorState

private abbrev cs := RawSpend.cells

theorem witnessBytes (i : Input s extra) (e : ReleaseHost.Envelope) (auth : PresentedFrame.observe s
    ((PresentedAdmission.authenticated s).get i.admission)=some e) (wire : e.stream=i.stream)
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st) :
    let p := PresentedExecution.ports s cs extra
    UlebSelect.Encoded p.stream (p.source.get f) i.stream := by
  intro p pos live bit
  have bound : pos<s.stream := i.streamSize ▸ live
  obtain ⟨_,_,_,same⟩ := old.1.record
  let src := (PresentedAdmission.authenticated s).get i.admission
  have kept : (PresentedScan.authenticated s).get (p.source.get f)=src := by
    have source : p.source = MountedSeed.scan s extra := rfl
    rw [source,PresentedScan.authenticated,Layout.inside_get]
    exact congrArg (PresentedAdmission.authenticated s).get same
  let off : Fin s.stream := ⟨pos,bound⟩
  have bytes := (PresentedFrame.stream_eq s src e auth).trans wire
  have at_ : octet src (PresentedFrame.streamPin s off)=i.stream[pos] := by
    have v := List.getElem_ofFn (f:=fun j => octet src (PresentedFrame.streamPin s j)) (i:=pos) (by simpa only [List.length_ofFn] using bound)
    have eq := congrArg (fun bs : Bytes => bs[pos]?) bytes
    rw [List.getElem?_eq_getElem (by simpa using bound),List.getElem?_eq_getElem live] at eq
    exact v.symm.trans (Option.some.inj eq)
  change (p.source.get f) (if h : pos<s.stream then (PresentedScan.authenticated s).pin (PresentedFrame.streamPin s ⟨pos,h⟩ bit) else _)=_
  rw [dif_pos bound]
  exact (congrFun kept (PresentedFrame.streamPin s off bit)).trans ((octet_at src _ bit).symm.trans (congrArg (fun b : UInt8 => b.toBitVec.getLsbD bit.val) at_))

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.size StoreFrame.size RawSpend.cells MeteredCall.Size

/-- Moving the cursor changes only the unread witness suffix. It leaves
the scanner's decision, pooled counters and every live ordinal intact. -/
theorem consumeTo (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (pos : Nat) (fit : pos≤i.stream.length) (bounded : pos<2^64)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (ports s extra).streamPosition) :
    holds i refs os ((ports s extra).streamPosition.put f (fun j => pos.testBit j.val)) {st with stream:=i.stream.drop pos} := by
  let w := workspace extra
  let cursor := (ports s extra).streamPosition
  let g := cursor.put f (fun j => pos.testBit j.val)
  have same {k} (p : Layout k (M s extra)) (off : before p cursor) : p.get g=p.get f := by
    funext j;simp only [Layout.get,g,Layout.put,off j]
  have at_ : streamAt s extra g=pos := by
    change (bits (cursor.get (cursor.put f _))).toNat=pos
    rw [Layout.get_put]
    exact number_of (fun j : Fin 64 => pos.testBit j.val) id pos bounded (fun _ => rfl)
  have store := same (MountedSeed.store s extra) (before_symm _ _ (PresentedWalk.controlField_store s 64 cs w 96 64 (by decide)))
  have scanned := same (MountedSeed.scan s extra) (PresentedWalk.scanned_controlField s 64 cs w 96 64 (by decide))
  have context : (extension s cs extra).get g=(extension s cs extra).get f :=
    congrArg (fun v => (Product.right _ extra).get v) (same (PresentedWalk.extension s 64 cs w)
      (before_symm _ _ (PresentedWalk.controlField_extension s 64 cs w 96 64 (by decide))))
  have guard := congrFun (same (MountedCursor.guardSlot s 64 cs w)
    (PresentedWalk.controlField_before s 64 cs w 161 96 1 64 (by decide) (by decide) (by decide))) 0
  change g ((MountedCursor.guardSlot s 64 cs w).pin 0)=f ((MountedCursor.guardSlot s 64 cs w).pin 0) at guard
  rw [MountedCursor.guardPin] at guard
  change holds i refs os g _
  refine ⟨⟨scanned ▸ old.1.record,?_,old.1.fits,?_,old.1.room,show streamAt s extra g≤i.stream.length by rw [at_];exact fit,?_,context ▸ old.1.context,guard.trans old.1.overflow,store.symm ▸ old.1.ages,old.1.count⟩,?_,old.2.2⟩
  · exact store ▸ ArithmeticCall.preservedStore old.1.values _ rfl rfl
  · exact (congrArg (fun v => (StoreFrame.counters 64 cs).get v) store).trans old.1.counters
  · rw [at_]
  · apply old.2.1.transfer old.2.2
    · intro slot
      exact same _ (PresentedWalk.controlField_before s 64 cs w (162+8*slot.val) 96 8 64 (by change 162+8*slot.val+8≤162+8*RoutineDepth.repeatLimit;have := slot.isLt;omega) (by decide) (by omega))
    · exact fun slot h => same slot (borrow slot h)

end RegScript.NanoBase.MountedTrace
