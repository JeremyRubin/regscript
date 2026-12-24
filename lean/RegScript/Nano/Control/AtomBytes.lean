import RegScript.Nano.Control.AtomPrefix
import RegScript.Nano.Mounted.Selector
import RegScript.Nano.Mounted.Effects

namespace RegScript.NanoBase.MountedTrace
open ProgramTokens ReleaseControl CandidateProbe MountedScan PresentedExecution TapeWalk

theorem prefixAt (s : PresentedFrame.Shape) (extra : Nat) (f : Frame (M s extra))
    (a : Frame (PresentedAdmission.size s))
    (kept : (PresentedScan.retained s).get ((MountedSeed.scan s extra).get f)=a)
    (pc len : Nat) (data rest : Bytes) (part : (((registers s a).bytes.toList).drop pc).take len=data++rest) :
    ∀ j (fit : j<data.length),octet f ((ports s extra).bytes (pc+j))=data[j] := by
  intro j fit
  let bs := (registers s a).bytes.toList
  have local_ : ((bs.drop pc).take len)[j]?=some data[j] := by rw [part,List.getElem?_append_left fit,List.getElem?_eq_getElem fit]
  rw [List.getElem?_take] at local_
  split at local_
  · rw [List.getElem?_drop] at local_
    obtain ⟨inside,b⟩ := List.getElem?_eq_some_iff.mp local_
    have bound : pc+j<PresentedScan.cap s := by simpa [bs] using inside
    exact (TapeBytes.byte s 64 RawSpend.cells (workspace extra) f a kept (pc+j) bound).trans b
  · contradiction

theorem ordinaryPins (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (held : holds i refs os f st) {pc len w : Nat} {h : UInt8} {args : Bytes}
    (tok : reader i pc len refs.length=.atom w (.ordinary h args)) :
    w=1+args.length ∧ ∀ j (hj : j<(h::args).length),octet f ((ports s extra).bytes (pc+j))=(h::args)[j] := by
  obtain ⟨_,_,record⟩ := held.1.record
  obtain ⟨width,rest,part⟩ := TapeBytes.ordinaryPrefix _ _ _ _ _ _ _ _ _ tok
  exact ⟨width,prefixAt s extra f i.admission record.2 pc len (h::args) rest part⟩

end RegScript.NanoBase.MountedTrace
