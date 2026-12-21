import RegScript.Nano.Site.Slots
import RegScript.Nano.Control.TapeBytes
import RegScript.Nano.Control.LocatedValue
import RegScript.Nano.Meter.MeterViews

namespace RegScript.NanoBase.WalkSite
open OperandFrame CandidateProbe TapeWalk WalkTransaction MountedScan

set_option maxRecDepth 8192

/-- The scanner, selected bytes and ordered repeat slots remain readable
while the locator accumulates its answer in the transaction workspace. -/
theorem mountedReadable (s : PresentedFrame.Shape) (bs cs ext : Nat) (work : Layout width ext)
    (f : Frame (PresentedWalk.size s bs cs ext)) (a : Frame (PresentedAdmission.size s)) (d : ReleaseControl.Directory)
    (records : MountedDirectory.Result s a d ((PresentedWalk.scanned s bs cs ext).get f) false) :
    let p := PresentedWalk.pins s bs cs ext
    let w := (PresentedWalk.extension s bs cs ext).inside work
    let wire := (registers s a).bytes.toList
    Readable p (nextSite w) f (ProgramTokens.source d false wire) (byteValue wire) (ordinalValue p f) := by
  let p := PresentedWalk.pins s bs cs ext
  let source := PresentedWalk.scanned s bs cs ext
  let w := (PresentedWalk.extension s bs cs ext).inside work
  let wire := (registers s a).bytes.toList
  have apart : before source w := outside_embedding _ work source (PresentedWalk.scanned_extension s bs cs ext)
  refine ⟨ProgramTokens.source_fits d false wire,TapeBytes.loaded s bs cs ext f a d records false,
    fun i => off_next w _ (apart _),fun k i => off_next w _ (apart _),?_,?_,?_⟩
  · intro k i
    have off := PresentedWalk.controlField_extension s bs cs ext (162+8*k.val) 8 (by have := k.isLt;change 162+8*k.val+8≤162+8*RoutineDepth.repeatLimit;omega)
    exact off_next w _ (outside_embedding _ work _ off i)
  · intro k hk
    have got := congrArg UInt8.toNat (TapeBytes.byte s bs cs ext f a records.2 k hk)
    change number f (p.bytes k)=_
    change (octet f (p.bytes k)).toNat=((registers s a).bytes.toList[k]?.getD 0).toNat
    rw [List.getElem?_eq_getElem (by rw [Vector.length_toList];exact hk),Option.getD_some];exact got
  · intro k;simp only [ordinalValue,dif_pos k.isLt]

/-- Charging an opcode leaves the loop-index inputs to HERE and SAVE
unchanged, including each enclosing repeat in its original order. -/
theorem stableOrdinals (ok : MeterViews.Stable s bs cs ext f g) :
    ordinalValue (PresentedWalk.pins s bs cs ext) g=ordinalValue (PresentedWalk.pins s bs cs ext) f := by
  funext k
  unfold ordinalValue
  split
  · rename_i h
    have keep := MeterViews.field ok (162+8*k) 8 (by omega)
    exact congrArg (fun val => (bits val).toNat) keep
  · rfl

end RegScript.NanoBase.WalkSite
