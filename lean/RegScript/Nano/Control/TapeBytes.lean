import RegScript.Nano.Mounted.Directory
import RegScript.Nano.Mounted.Cursor
import RegScript.ReleaseRepeatBounds

set_option maxRecDepth 8192
namespace RegScript.NanoBase.TapeBytes
open MountedScan ProgramTokens CandidateProbe TapeWalk ReleaseControl

private theorem tokenLoop (h : UInt8) (tail : Bytes) (o : Option ReleaseControl.Frame) (last : UInt8) (size : Nat)
    (hit : token h tail o=.loop last size) : ∃ body rest, o=some (.ordinary (.loop last body rest)) ∧ size=body.length := by
  cases o with
  | none => contradiction
  | some v =>
    cases v with
    | special => contradiction
    | ordinary w =>
      cases w <;> simp [token] at hit
      obtain ⟨rfl,rfl⟩ := hit;exact ⟨_,_,rfl,rfl⟩

/-- Every accepted repeat count is the physical byte immediately after
the opcode, over the precise bounded input interval. -/
theorem repeatFields (d : Directory) (mode : Option Nat) (bytes : Bytes) (pc len loops : Nat) (last : UInt8) (w : Nat)
    (op : source d mode bytes pc len loops=.loop last w) : bytes[pc+1]?=some last ∧ w<256 := by
  have inside : ((bytes.drop pc).take len)[1]?=some last ∧ w<256 := by
    cases parts : (bytes.drop pc).take len with
    | nil => simp [source,parts] at op
    | cons h tail =>
      simp only [source,parts] at op
      obtain ⟨body,rest,decoded,rfl⟩ := tokenLoop h tail _ last w op
      rw [CompiledScan.read_eq,Scanner.frame_eq] at decoded
      obtain ⟨k,bound⟩ := ReleaseControl.loop_operands d mode loops h last tail body rest decoded
      refine ⟨?_,bound⟩
      cases tail with | nil => contradiction | cons a as => exact k
  obtain ⟨atOne,bound⟩ := inside
  refine ⟨?_,bound⟩
  rw [List.getElem?_take] at atOne
  split at atOne
  · simpa only [List.getElem?_drop] using atOne
  · contradiction

private theorem align (a : Layout n m) (b : Layout k n) (c : Layout t k) (f : Frame m) (i : Fin t) :
    f (((a.inside b).inside c).pin i)=a.get f ((b.inside c).pin i) := rfl

attribute [local irreducible] PresentedDirectory.capacity DirectoryMachine.size PresentedAdmission.size
  ScanMachine.caller DirectoryMachine.bytes PresentedAdmission.directory

theorem byte (s : PresentedFrame.Shape) (bs cs extra : Nat) (f : Frame (PresentedWalk.size s bs cs extra))
    (a : Frame (PresentedAdmission.size s))
    (retained : (PresentedScan.retained s).get ((PresentedWalk.scanned s bs cs extra).get f)=a)
    (j : Nat) (inCap : j<PresentedScan.cap s) :
    octet f ((PresentedWalk.pins s bs cs extra).bytes j)=(registers s a).bytes[j] := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k size
  rw [octet_at _ _ ⟨k,size⟩]
  let frame := (PresentedWalk.scanned s bs cs extra).get f
  have port := MountedScan.pinByte s frame a retained ⟨j,inCap⟩ ⟨k,size⟩
  change frame (PresentedWalk.wire s j ⟨k,size⟩)=_
  unfold PresentedWalk.wire
  split
  · exact (align (PresentedScan.host s) ((PresentedScan.admission s).inside (PresentedAdmission.directory s))
      (DirectoryMachine.bytes (PresentedScan.cap s)) frame ⟨8*j+k,by omega⟩).trans port
  · rename_i outside;exact False.elim (outside inCap)

theorem count (s : PresentedFrame.Shape) (bs cs extra : Nat) (f : Frame (PresentedWalk.size s bs cs extra))
    (a : Frame (PresentedAdmission.size s)) (d : Directory)
    (retained : (PresentedScan.retained s).get ((PresentedWalk.scanned s bs cs extra).get f)=a)
    (mode : Option Nat) (pc len loops : Nat) (last : UInt8) (w : Nat)
    (op : source d mode (registers s a).bytes.toList pc len loops=.loop last w) :
    octet f ((PresentedWalk.pins s bs cs extra).bytes (pc+1))=last := by
  obtain ⟨inside,raw⟩ := List.getElem?_eq_some_iff.mp (repeatFields _ _ _ _ _ _ _ _ op).1
  have bound : pc+1<PresentedScan.cap s := by simpa using inside
  exact (byte s bs cs extra f a retained (pc+1) bound).trans raw

theorem loaded (s : PresentedFrame.Shape) (bs cs extra : Nat) (f : Frame (PresentedWalk.size s bs cs extra))
    (a : Frame (PresentedAdmission.size s)) (d : Directory)
    (record : MountedDirectory.Result s a d ((PresentedWalk.scanned s bs cs extra).get f) false)
    (definition : Bool) :
    (TapeStep.table (PresentedWalk.pins s bs cs extra) definition).get f =
      ProgramFrame.inputFrame (PresentedScan.cap s) (source d none (registers s a).bytes.toList) false := by
  cases definition <;> exact record.1

end RegScript.NanoBase.TapeBytes
