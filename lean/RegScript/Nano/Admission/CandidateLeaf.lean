import RegScript.Nano.Hashing.DigestPins
import RegScript.Nano.Admission.CandidateProbe

namespace RegScript.NanoBase.CandidateLeaf
open CandidateProbe WalkSha

private def header (length : Nat) : Bytes :=
  let tag := Hash.sha256 "TapLeaf".toUTF8.data.toList
  tag++tag++(0xda::Host.compact length)

private abbrev ByteSource (n : Nat) := Fin 8 → Source n

private def text (b : UInt8) : ByteSource n := fun i => .literal (b.toBitVec.getLsbD i.val)
private def wires (b : BytePins n) : ByteSource n := fun i => .pin (b i)

private def message (p : List (BytePins n)) : List (ByteSource n) :=
  (header p.length).map text ++ p.map wires

private def wire (p : List (BytePins n)) (pos : Nat) (i : Fin 8) :=
  match (message p)[pos]? with
  | some b => b i
  | none => .literal false

private def octetOf (f : Frame n) (b : ByteSource n) : UInt8 := ⟨bits (fun i => (b i).read f)⟩

private theorem contents (p : List (BytePins n)) (f : Frame n) :
    (message p).map (octetOf f) = header p.length ++ p.map (octet f) := by
  have literal (b : UInt8) : octetOf f (text b)=b := by
    apply UInt8.toBitVec_inj.mp
    exact BitVec.eq_of_getLsbD_eq fun i h => bits_at _ ⟨i,h⟩
  simp [message,List.map_map,Function.comp_def,literal]
  intro a _;rfl

/-- Hash the tagged leaf in successive 64-byte blocks. The message
length changes the number of blocks, while every block reuses the same
compression scratch and reads the live program directly from its pins. -/
def body (p : List (BytePins n)) (src : Layout n m) (work : Layout width m) : Body m :=
  ControlBranch.lower (digest src (wire p) (message p).length work)

def leaf (work : Layout width m) : List (BytePins m) :=
  List.ofFn fun j : Fin 32 => fun i : Fin 8 => work.pin (state.pin ⟨8*(31-j.val)+i.val,by have := j.isLt;have := i.isLt;omega⟩)

@[simp] theorem leaf_length (work : Layout width m) : (leaf work).length=32 := List.length_ofFn

private theorem leaf_bytes (work : Layout width m) (f : Frame m) :
    (leaf work).map (octet f)=digestBytes (work.get f) := by
  simp only [leaf,List.map_ofFn,digestBytes]
  apply congrArg List.ofFn
  funext j
  apply UInt8.toBitVec_inj.mp
  apply congrArg bits
  funext i
  simp [digestPin,j.isLt,Source.read,Layout.get]

theorem body_eq (p : List (BytePins n)) (src : Layout n m) (work : Layout width m) (f : Frame m)
    (off : OperandFrame.before src work) :
    ∃ g, run (body p src work) f=some g ∧ (leaf work).map (octet g)=Candidate.tapLeaf (p.map (octet (src.get f))) ∧
      ∀ j, work.localPin j=none → g j=f j := by
  let msg := message p
  let xs := msg.map (octetOf (src.get f))
  have sz : xs.length=msg.length := List.length_map _
  have hash : Hash.sha256 xs=Candidate.tapLeaf (p.map (octet (src.get f))) := by
    rw [show xs=_ from contents p (src.get f)]
    simp [Candidate.tapLeaf,Host.tagged,Host.varBytes,header,List.append_assoc]
  have encoded (pos) (h : pos<xs.length) (i : Fin 8) :
      (wire p pos i).read (src.get f)=xs[pos].toBitVec.getLsbD i.val := by
    have bound : pos<(message p).length := sz ▸ h
    simp only [xs,List.getElem_map,wire,List.getElem?_eq_getElem bound,octetOf]
    exact (bits_at (fun j => ((message p)[pos] j).read (src.get f)) i).symm
  obtain ⟨g,done_,value,kept⟩ := digest_pins src (wire p) work xs f (fun _ _ _ j _ => off j) encoded
  rw [sz] at done_
  exact ⟨g,(ControlBranch.correct ..).trans done_,(leaf_bytes ..).trans (value.trans hash),kept⟩

end RegScript.NanoBase.CandidateLeaf
