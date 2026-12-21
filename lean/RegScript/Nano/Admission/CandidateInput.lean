import RegScript.Nano.Admission.CandidateFrame

namespace RegScript.NanoBase.CandidateFrame
open Auth CandidatePorts CandidateProbe

private def buffer (xs : Bytes) : ByteArray := ⟨xs.toArray⟩

def forWidth (item path : Bytes) (scriptLength limit : Nat) : Shape :=
  prepareShape ⟨(buffer item).size,path.length,scriptLength,limit⟩

def shape (item path script : Bytes) (limit : Nat) : Shape := forWidth item path script.length limit

private def pathData (xs : Bytes) : Frame (8*xs.length) := fun i => Symbol.bitAt (buffer xs) i.val

def encodeWith (item path : Bytes) (scriptLength : Nat) (script : Frame (8*scriptLength)) (paid limit : Nat) :
    Frame (size (forWidth item path scriptLength limit)) :=
  let s := forWidth item path scriptLength limit
  let f := (decoder s).put (fun _ => false) (DecodedFrame.encode (buffer item) paid)
  let g := (pathRegion s).put f (pathData path)
  (src s).put (fun _ => false) ((scriptRegion s).put g script)

def encode (item path script : Bytes) (paid limit : Nat) : Frame (size (shape item path script limit)) :=
  encodeWith item path script.length (pathData script) paid limit

private theorem roundtrip {n m : Nat} (xs : Bytes) (equal : n=xs.length) (pins : Fin n → BytePins m)
    (f : Frame m) (live : ∀ i j, f (pins i j) = Symbol.bitAt (buffer xs) (8*i.val+j.val)) :
    (List.ofFn pins).map (octet f) = xs := by
  apply List.ext_getElem
  · simp [equal]
  · intro i inside inxs
    have hin : i<n := by omega
    simp only [List.getElem_map,List.getElem_ofFn]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [octet_at f _ ⟨j,hj⟩,live]
    have get : (buffer xs)[i]? = some xs[i] := by
      have big : i < (buffer xs).size := by simp [buffer,ByteArray.size,inxs]
      rw [getElem?_pos (buffer xs) i big]; change some (xs.toArray[i]) = _; exact congrArg some (List.getElem_toArray ..)
    simp only [Symbol.bitAt,show (8*i+j)/8=i by omega,show (8*i+j)%8=j by omega,get,Option.getD_some]
    rfl

theorem encode_eq (item p k : Bytes) (paid limit : Nat) :
    let s := shape item p k limit
    let f := encode item p k paid limit
    programInput s f = item ∧ pathInput s f = p ∧ scriptInput s f = k ∧ amount s f = min paid 4000001 := by
  let s := shape item p k limit
  let f := encode item p k paid limit
  let pv : Frame (8*s.siblings) := pathData p
  let kv : Frame (8*s.script) := pathData k
  let initial := (decoder s).put (fun _ => false) (DecodedFrame.encode (buffer item) paid)
  let withPath := (pathRegion s).put initial pv
  have argsView : (src s).get f = (scriptRegion s).put withPath kv := Layout.get_put ..
  have apart {a b n m w : Nat} (ha : a+n ≤ w) (hb : b+m ≤ w) (sep : b+m ≤ a) (i : Fin m) :
      (Layout.slice a ha).localPin ((Layout.slice b hb).pin i) = none := by
    have := i.isLt; simp [Layout.slice]; omega
  have decoded : (decoder s).get ((src s).get f) = DecodedFrame.encode (buffer item) paid := by
    rw [argsView,Stream.elsewhere (scriptRegion s) (decoder s) (fun i => apart _ _ (by omega) i)]
    dsimp only [withPath]
    rw [Stream.elsewhere (pathRegion s) (decoder s) (fun i => apart _ _ (by omega) i)]
    exact Layout.get_put ..
  have paths : (pathRegion s).get ((src s).get f) = pv := by
    rw [argsView,Stream.elsewhere (scriptRegion s) (pathRegion s) (fun i => apart _ _ (by omega) i)]
    exact Layout.get_put ..
  have spent : (scriptRegion s).get ((src s).get f) = kv := by rw [argsView,Layout.get_put]
  change programInput s f = item ∧ pathInput s f = p ∧ scriptInput s f = k ∧ amount s f = _
  constructor
  · apply roundtrip item (show s.item=item.length by simp [s,shape,forWidth,prepareShape,buffer,ByteArray.size])
    intro i j
    let at_ : Fin (8*s.item) := ⟨8*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩
    change (decoder s).get ((src s).get f) ((DecodedFrame.raw s.item).pin at_) = _
    rw [decoded]; exact DecodedFrame.encode_raw _ _ _
  constructor
  · apply roundtrip p rfl
    intro i j
    change (pathRegion s).get ((src s).get f) ⟨8*i.val+j.val,_⟩ = _
    rw [paths]; rfl
  constructor
  · apply roundtrip k rfl
    intro i j
    change (scriptRegion s).get ((src s).get f) ⟨8*i.val+j.val,_⟩ = _
    rw [spent]; rfl
  · change DecodedFrame.amount s.item ((decoder s).get ((src s).get f)) = _
    rw [decoded]; exact DecodedFrame.encode_amount _ _

def evaluate (item path script : Bytes) (paid : Nat) : Option Candidate.Selected :=
  let s := shape item path script paid
  (run (body s) (encode item path script paid paid)).map (selected s)

theorem evaluate_eq (item path script : Bytes) (paid : Nat) :
    evaluate item path script paid =
      if item.length ≤ paid ∧ paid ≤ DecodedFrame.maximum then
        Candidate.spec item path script (FourHWire.decode ⟨item.toArray⟩ paid) else none := by
  let s := shape item path script paid
  let f := encode item path script paid paid
  obtain ⟨raw,pathEq,scriptEq,budget⟩ := encode_eq item path script paid paid
  have length : s.item=item.length := by simp [s,shape,forWidth,prepareShape,buffer,ByteArray.size]
  unfold evaluate
  rw [body_eq s f paid (Nat.le_refl _) budget,raw,pathEq,scriptEq,length]

end RegScript.NanoBase.CandidateFrame
