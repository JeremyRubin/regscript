import RegScript.Nano.Transaction.Installation

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace RegScript.NanoBase.RawSpend.TransactionArm
open CandidateProbe

def leafSlice (s : PresentedFrame.Shape) (i : Fin 32) (bit : Fin 8) :=
  (PresentedScan.authenticated s).pin (PresentedFrame.leafPin s i bit)

def annexSlice (s : PresentedFrame.Shape) (i : Fin (s.annex.getD 0)) (bit : Fin 8) :=
  (PresentedScan.authenticated s).pin (PresentedFrame.annexPin s i bit)

private theorem leafSize (s : PresentedFrame.Shape) (f : Frame (PresentedFrame.size s))
    (e : ReleaseHost.Envelope) (good : PresentedFrame.observe s f=some e) : e.leaf.length=32 := by
  unfold PresentedFrame.observe at good
  simp only [bind,Option.bind_eq_some_iff] at good
  obtain ⟨⟨c,hdr,off⟩,hc,finish⟩ := good
  cases finish
  unfold CandidateHeader.observe at hc
  simp only [bind,Option.bind_eq_some_iff] at hc
  obtain ⟨⟨h,pos⟩,_,out⟩ := hc
  cases out;exact CandidateFrame.leaf_width ..

private theorem annexShape (n : Option Nat) (byte : Fin (n.getD 0) → UInt8) :
    let e := if n.isSome then some (List.ofFn byte) else none
    e.map List.length=n ∧ List.ofFn byte=e.getD [] := by
  cases n <;> simp

/-- SIGHASH loads the leaf and optional annex from authenticated
witness outputs on the retained caller frame. -/
theorem witnessHash (s : PresentedFrame.Shape) (a : Frame (PresentedAdmission.size s))
    (scan : Frame (PresentedScan.size s)) (e : ReleaseHost.Envelope)
    (kept : (PresentedScan.retained s).get scan=a)
    (good : PresentedFrame.observe s ((PresentedAdmission.authenticated s).get a)=some e) :
    (List.ofFn (leafSlice s)).map (octet scan)=e.leaf ∧ e.annex.map List.length=s.annex ∧
      (List.ofFn (annexSlice s)).map (octet scan)=e.annex.getD [] := by
  let source := (PresentedAdmission.authenticated s).get a
  have shared : (PresentedScan.authenticated s).get scan=source := by
    change (PresentedAdmission.authenticated s).get ((PresentedScan.retained s).get scan)=source
    rw [kept]
  have bits_ (i j) : scan (leafSlice s i j)=(e.leaf[i.val]!).toBitVec.getLsbD j.val :=
    (congrFun shared (PresentedFrame.leafPin s i j)).trans (PresentedFrame.leaf_bit s source e good i j)
  have width := leafSize s source e good
  constructor
  · rw [List.map_ofFn];apply List.ext_getElem
    · simp [width]
    · intro k inside live
      rw [List.getElem_ofFn]
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j small
      exact (octet_at scan _ ⟨j,small⟩).trans ((bits_ ⟨k,by simpa using inside⟩ ⟨j,small⟩).trans
        (congrArg (fun v : UInt8 => v.toBitVec.getLsbD j) (getElem!_pos e.leaf k live)))
  · have ann := PresentedFrame.annex_eq s source e good
    have bytes : (List.ofFn (annexSlice s)).map (octet scan)=List.ofFn (fun i => octet source (PresentedFrame.annexPin s i)) := by
      rw [List.map_ofFn];apply congrArg List.ofFn;funext i
      change octet ((PresentedScan.authenticated s).get scan) _=_;rw [shared]
    rw [bytes,←ann]
    exact annexShape s.annex _

end RegScript.NanoBase.RawSpend.TransactionArm
