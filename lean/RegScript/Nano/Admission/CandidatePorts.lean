import RegScript.Nano.Admission.CandidateProbe
import RegScript.Nano.FourH.Frame

namespace RegScript.NanoBase.CandidatePorts
open CandidateProbe Auth

structure Shape where
  item : Nat
  siblings : Nat
  script : Nat
  witnessLimit : Nat

def capacity (s : Shape) := min DecodedFrame.maximum (16*s.witnessLimit)
def args (s : Shape) := DecodedFrame.size s.item + 8*s.siblings + 8*s.script

def decoder (s : Shape) : Layout (DecodedFrame.size s.item) (args s) := Layout.slice 0 (by unfold args; omega)
def pathRegion (s : Shape) : Layout (8*s.siblings) (args s) := Layout.slice (DecodedFrame.size s.item) (by unfold args; omega)
def scriptRegion (s : Shape) : Layout (8*s.script) (args s) := Layout.slice (DecodedFrame.size s.item+8*s.siblings) (by unfold args; omega)

def atByte (region : Layout (8*n) a) (i : Fin n) : BytePins a :=
  fun j => region.pin ⟨8*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩

def path (s : Shape) := List.ofFn (atByte (pathRegion s))
def script (s : Shape) := List.ofFn (atByte (scriptRegion s))

def raw (s : Shape) : List (BytePins (args s)) :=
  List.ofFn fun i : Fin s.item => fun j => (decoder s).pin (atByte (DecodedFrame.raw s.item) i j)

def expanded (s : Shape) : List (BytePins (args s)) :=
  List.ofFn fun i : Fin (capacity s) => fun j =>
    (decoder s).pin (DecodedFrame.bytePin s.item ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left ..)⟩ j)

def length (s : Shape) : List (BytePins (args s)) :=
  List.ofFn fun i : Fin 4 => fun j =>
    (decoder s).pin (DecodedFrame.lengthPin s.item ⟨8*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩)

@[simp] theorem path_size (s : Shape) : (path s).length=s.siblings := by simp [path]
@[simp] theorem script_size (s : Shape) : (script s).length=s.script := by simp [script]
@[simp] theorem raw_size (s : Shape) : (raw s).length=s.item := by simp [raw]
@[simp] theorem expanded_size (s : Shape) : (expanded s).length=capacity s := by simp [expanded]
@[simp] theorem length_size (s : Shape) : (length s).length=4 := by simp [length]

theorem input_bit (s : Shape) (f : Frame (args s)) (i : Fin (8*s.item)) :
    (decoder s).get f ((DecodedFrame.raw s.item).pin i) =
      Auth.Symbol.bitAt ⟨((raw s).map (octet f)).toArray⟩ i.val := by
  have bound : i.val/8 < s.item := by have := i.isLt; omega
  let bs : ByteArray := ⟨((raw s).map (octet f)).toArray⟩
  have size : bs.size = s.item := by simp [bs,ByteArray.size]
  let port := fun k => (decoder s).pin (atByte (DecodedFrame.raw s.item) ⟨i.val/8,bound⟩ k)
  have val : bs[i.val/8]? = some (octet f port) := by
    have got : i.val/8 < bs.size := by omega
    have arr : i.val/8 < ((raw s).map (octet f)).toArray.size := got
    rw [getElem?_pos bs _ got]
    change some (((raw s).map (octet f)).toArray[i.val/8]) = _
    simp [raw,port]
  change f ((decoder s).pin ((DecodedFrame.raw s.item).pin i)) = (bs[i.val/8]?.getD 0).toNat.testBit (i.val%8)
  rw [val,Option.getD_some]
  let j : Fin 8 := ⟨i.val%8,by omega⟩
  have fact := octet_at f port j
  have same : (⟨8*(i.val/8)+i.val%8,by omega⟩ : Fin (8*s.item)) = i := by apply Fin.ext; change 8*(i.val/8)+i.val%8=i.val; omega
  change _ = (octet f port).toBitVec.getLsbD j.val
  simpa only [atByte,port,same,j] using fact.symm

theorem expanded_prefix (s : Shape) (f : Frame (args s)) (n : Nat)
    (size : n = Auth.DecodedFrame.length s.item ((decoder s).get f)) (fits : n ≤ capacity s) :
    (((expanded s).map (octet f)).take n) = Auth.DecodedFrame.output s.item ((decoder s).get f) := by
  apply List.ext_getElem
  · simp [Auth.DecodedFrame.output_length,←size,Nat.min_eq_left fits]
  · intro i hi inside
    have live : i < n := by simpa [Auth.DecodedFrame.output_length,←size] using inside
    have ci : i < capacity s := Nat.lt_of_lt_of_le live fits
    have lim : i < Auth.DecodedFrame.maximum := Nat.lt_of_lt_of_le ci (Nat.min_le_left ..)
    simp only [List.getElem_take,List.getElem_map,expanded,List.getElem_ofFn]
    rw [←getElem!_pos (Auth.DecodedFrame.output s.item ((decoder s).get f)) i inside,
      Auth.DecodedFrame.output_byte _ _ ⟨i,lim⟩ (size ▸ live)]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [octet_at f _ ⟨j,hj⟩,Auth.DecodedFrame.byte_bit _ _ ⟨j,hj⟩]
    rfl

theorem length_bit (s : Shape) (f : Frame (args s)) (i : Fin 64) :
    f ((decoder s).pin (Auth.DecodedFrame.lengthPin s.item i)) =
      (Auth.DecodedFrame.length s.item ((decoder s).get f)).testBit i.val := by
  let v := fun j => f ((decoder s).pin (Auth.DecodedFrame.lengthPin s.item j))
  have word : v = Auth.WordFrame.word (bits v).toNat := by funext j; exact (bits_at v j).symm
  change v i = (Auth.WordFrame.number v).testBit i.val
  have read : Auth.WordFrame.number v = (bits v).toNat := by
    rw (occs := .pos [1]) [word]
    exact Auth.WordFrame.number_word _ (bits v).isLt
  rw [read]
  exact (bits_at v i).symm

end RegScript.NanoBase.CandidatePorts
