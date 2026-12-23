import RegScript.Nano.Presented.Pins
import RegScript.Nano.Directory.Machine
import RegScript.Nano.Control.RecordLayout

namespace RegScript.NanoBase.PresentedDirectory
open CandidateProbe

/-- The release expansion bound fixes the directory backing capacity
before either candidate is authenticated. -/
def capacity (s : PresentedFrame.Shape) := CandidatePorts.capacity s.candidate
def size (s : PresentedFrame.Shape) := PresentedFrame.size s + DirectoryMachine.size (capacity s)
def source (s : PresentedFrame.Shape) := Product.left (PresentedFrame.size s) (DirectoryMachine.size (capacity s))
def directory (s : PresentedFrame.Shape) := Product.right (PresentedFrame.size s) (DirectoryMachine.size (capacity s))

private def gather (dst : Layout w m) (lanes : Fin w → Source n) : Body (n+m) :=
  (Product.left n m).load ((Product.right n m).inside dst) lanes (List.finRange w)

private theorem gather_eq (dst : Layout w m) (lanes : Fin w → Source n) (a : Frame n) (b : Frame m) :
    run (gather dst lanes) (Product.pack a b) =
      some (Product.pack a (dst.put b (fun i => (lanes i).read a))) := by
  have apart (i : Fin n) : ((Product.right n m).inside dst).localPin ((Product.left n m).pin i) = none := by
    simp [Layout.inside,Product.left,Product.right,Layout.slice,Nat.not_le_of_gt i.isLt]
  rw [gather,Layout.load_all _ _ apart,Product.left_get,Layout.inside_put,Product.right_get,Product.right_put]

private theorem groups (a : Frame n) (b : Frame m) (d : Layout w m) (r t u v : Layout 32 m)
    (bs : Fin w → Source n) (l p c q : Fin 32 → Source n) :
    run (.seq (gather d bs) (.seq (gather r l) (.seq (gather t p) (.seq (gather u c) (gather v q))))) (Product.pack a b) =
      some (Product.pack a (v.put (u.put (t.put (r.put (d.put b (fun i => (bs i).read a))
        (fun i => (l i).read a)) (fun i => (p i).read a)) (fun i => (c i).read a)) (fun i => (q i).read a))) := by
  rw [run,gather_eq,Option.bind_some,run,gather_eq,Option.bind_some,run,gather_eq,Option.bind_some,run,gather_eq,Option.bind_some,gather_eq]

private theorem joined (first : Body n) (valid : Fin n) (bridge : Body (n+m)) (last : Body m)
    (seed : Frame n → Frame m → Frame m)
    (wire : ∀ a b, run bridge (Product.pack a b) = some (Product.pack a (seed a b)))
    (a : Frame n) (b : Frame m) :
    run (.seq ((Product.left n m).link first) (.branch ((Product.left n m).pin valid) (.seq bridge ((Product.right n m).link last)) .reject)) (Product.pack a b) =
      (run first a).bind (fun x => if x valid then (run last (seed x b)).map (Product.pack x) else none) := by
  rw [run,Product.run_left]
  cases result : run first a with
  | none => rfl
  | some x =>
    simp only [Option.map_some,Option.bind_some,run,Product.pack_left]
    cases x valid <;> simp only [Bool.false_eq_true,if_false,if_true,wire,Option.bind_some,Product.run_right]

private def byteLane (s : PresentedFrame.Shape) (i : Fin (8*capacity s)) : Source (PresentedFrame.size s) :=
  .pin (PresentedFrame.programBytePin s ⟨i.val/8,by
    have div : i.val/8 < capacity s := by have := i.isLt; omega
    exact Nat.lt_of_lt_of_le div (Nat.min_le_left ..)⟩ ⟨i.val%8,Nat.mod_lt _ (by decide)⟩)

private def lengthLane (s : PresentedFrame.Shape) (i : Fin 32) : Source (PresentedFrame.size s) :=
  .pin (PresentedFrame.programLengthPin s ⟨i.val,by have := i.isLt; omega⟩)
private def cursorLane (s : PresentedFrame.Shape) (i : Fin 32) : Source (PresentedFrame.size s) :=
  .pin (PresentedFrame.directoryPin s i)
private def bankLane (s : PresentedFrame.Shape) (i : Fin 32) : Source (PresentedFrame.size s) :=
  if h : i.val < 7 then .pin (PresentedFrame.headerPin s ⟨28+i.val,by omega⟩) else .literal false

private def routineLane (s : PresentedFrame.Shape) (i : Fin 32) : Source (PresentedFrame.size s) :=
  if h : i.val < 8 then .pin (PresentedFrame.headerPin s ⟨37+i.val,by omega⟩) else .literal false

private def copyInputs (s : PresentedFrame.Shape) : Body (size s) :=
  let c := capacity s
  .seq (gather (DirectoryMachine.bytes c) (byteLane s))
    (.seq (gather (DirectoryMachine.words c DirectoryMachine.live) (lengthLane s))
      (.seq (gather (DirectoryMachine.words c DirectoryMachine.position) (cursorLane s))
        (.seq (gather (DirectoryMachine.words c DirectoryMachine.banks) (bankLane s))
          (gather (DirectoryMachine.words c DirectoryMachine.routines) (routineLane s)))))

def seeded (s : PresentedFrame.Shape) (a : Frame (PresentedFrame.size s)) (f : Frame (DirectoryMachine.size (capacity s))) :=
  let c := capacity s
  let bs := (DirectoryMachine.bytes c).put f (fun i => (byteLane s i).read a)
  let live := (DirectoryMachine.words c DirectoryMachine.live).put bs (fun i => (lengthLane s i).read a)
  let pos := (DirectoryMachine.words c DirectoryMachine.position).put live (fun i => (cursorLane s i).read a)
  let banks := (DirectoryMachine.words c DirectoryMachine.banks).put pos (fun i => (bankLane s i).read a)
  (DirectoryMachine.words c DirectoryMachine.routines).put banks (fun i => (routineLane s i).read a)

private def byteBuffer (s : PresentedFrame.Shape) (a : Frame (PresentedFrame.size s)) (b : Frame (DirectoryMachine.size (capacity s))) :=
  (DirectoryMachine.bytes (capacity s)).put b (fun i => (byteLane s i).read a)

theorem seeded_state (s : PresentedFrame.Shape) (a : Frame (PresentedFrame.size s)) (b : Frame (DirectoryMachine.size (capacity s))) :
    DirectoryMachine.state (capacity s) (seeded s a b) =
      (((((DirectoryMachine.state (capacity s) (byteBuffer s a b)).set DirectoryMachine.live
        (bits (fun i => (lengthLane s i).read a))).set DirectoryMachine.position (bits (fun i => (cursorLane s i).read a))).set
        DirectoryMachine.banks (bits (fun i => (bankLane s i).read a))).set
        DirectoryMachine.routines (bits (fun i => (routineLane s i).read a))) := by
  let c := capacity s
  let p := DirectoryMachine.file c
  let bytes := byteBuffer s a b
  let size := (DirectoryMachine.words c DirectoryMachine.live).put bytes (fun i => (lengthLane s i).read a)
  let cursor := (DirectoryMachine.words c DirectoryMachine.position).put size (fun i => (cursorLane s i).read a)
  have one := DirectoryFile.view_put p bytes DirectoryMachine.live (fun i => (lengthLane s i).read a)
  have two := DirectoryFile.view_put p size DirectoryMachine.position (fun i => (cursorLane s i).read a)
  have three := DirectoryFile.view_put p cursor DirectoryMachine.banks (fun i => (bankLane s i).read a)
  change DirectoryMachine.state c size = _ at one
  change DirectoryMachine.state c cursor = (DirectoryMachine.state c size).set _ _ at two
  let banks := (DirectoryMachine.words c DirectoryMachine.banks).put cursor (fun i => (bankLane s i).read a)
  have four := DirectoryFile.view_put p banks DirectoryMachine.routines (fun i => (routineLane s i).read a)
  change DirectoryMachine.state c banks = (DirectoryMachine.state c cursor).set _ _ at three
  change DirectoryMachine.state c (seeded s a b) = (DirectoryMachine.state c banks).set _ _ at four
  rw [three,two,one] at four
  exact four

private theorem lengthWord (s : PresentedFrame.Shape) (a : Frame (PresentedFrame.size s)) (e : ReleaseHost.Envelope)
    (selected : PresentedFrame.observe s a=some e) :
    bits (fun i => (lengthLane s i).read a) = BitVec.ofNat 32 e.program.length := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bits_at _ ⟨i,hi⟩,BitVec.getLsbD_ofNat]
  simp only [hi,decide_true,Bool.true_and]
  exact PresentedFrame.length_bit s a e selected ⟨i,by omega⟩

/-- The directory reads the actual selected raw/4HALF program. This
statement permits any values outside its live range and in unused words. -/
theorem live_program (s : PresentedFrame.Shape) (a : Frame (PresentedFrame.size s)) (b : Frame (DirectoryMachine.size (capacity s)))
    (e : ReleaseHost.Envelope) (selected : PresentedFrame.observe s a=some e) (fit : e.program.length≤capacity s) :
    let st := DirectoryMachine.state (capacity s) (seeded s a b)
    (st.word DirectoryMachine.live).toNat=e.program.length ∧ st.bytes.toList.take e.program.length=e.program := by
  have public_ := seeded_state s a b
  rw [public_,lengthWord s a e selected]
  have small : e.program.length<2^32 := by
    have bound : capacity s ≤ 4000000 := Nat.min_le_left ..; omega
  constructor
  · simp only [DirectoryFile.State.set,show DirectoryMachine.live≠DirectoryMachine.routines by decide,
      show DirectoryMachine.live≠DirectoryMachine.banks by decide,
      show DirectoryMachine.live≠DirectoryMachine.position by decide,if_false,if_true,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  · let state := DirectoryMachine.state (capacity s) (byteBuffer s a b)
    change state.bytes.toList.take e.program.length = e.program
    apply List.ext_getElem
    · simp [fit]
    · intro j hj h
      have cj : j < capacity s := by omega
      rw [List.getElem_take]
      change (state.bytes[j]'cj) = _
      change ((Vector.ofFn fun i => octet (byteBuffer s a b) (DirectoryFile.dataPin (DirectoryMachine.file (capacity s)) i))[j]) = _
      rw [Vector.getElem_ofFn]
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      rw [octet_at _ _ ⟨k,hk⟩]
      let idx : Fin (8*capacity s) := ⟨8*j+k,by omega⟩
      have lane := congrFun ((DirectoryMachine.bytes (capacity s)).get_put b (fun i => (byteLane s i).read a)) idx
      change (byteBuffer s a b) ((DirectoryMachine.bytes (capacity s)).pin idx) = _
      apply lane.trans
      have row : idx.val/8=j := by dsimp [idx]; omega
      have bit : idx.val%8=k := by dsimp [idx]; omega
      let whole : Fin Auth.DecodedFrame.maximum := ⟨j,Nat.lt_of_lt_of_le cj (Nat.min_le_left ..)⟩
      change a (PresentedFrame.programBytePin s _ _) = _
      have rowPin : (⟨idx.val/8,by rw [row]; exact whole.isLt⟩ : Fin Auth.DecodedFrame.maximum) = whole := Fin.ext row
      have bitPin : (⟨idx.val%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨k,hk⟩ := Fin.ext bit
      rw [rowPin,bitPin]
      exact PresentedFrame.program_bit s a e selected whole ⟨k,hk⟩ h

private theorem bankWord (s : PresentedFrame.Shape) (a : Frame (PresentedFrame.size s)) :
    bits (fun i => (bankLane s i).read a) = BitVec.ofNat 32 (((bits (fun i => a (PresentedFrame.headerPin s i))).extractLsb' 28 7).toNat) := by
  let h := bits (fun i => a (PresentedFrame.headerPin s i))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bits_at _ ⟨i,hi⟩,BitVec.getLsbD_ofNat]
  change (bankLane s ⟨i,hi⟩).read a = (_ && (h.extractLsb' 28 7).getLsbD i)
  rw [BitVec.getLsbD_extractLsb']
  by_cases low : i<7
  · simp only [bankLane,low,dif_pos,Source.read,hi,decide_true,Bool.true_and]
    exact (bits_at (fun i => a (PresentedFrame.headerPin s i)) ⟨28+i,by omega⟩).symm
  · simp [bankLane,low,Source.read]

private theorem routineWord (s : PresentedFrame.Shape) (a : Frame (PresentedFrame.size s)) :
    bits (fun i => (routineLane s i).read a) = BitVec.ofNat 32 (((bits (fun i => a (PresentedFrame.headerPin s i))).extractLsb' 37 8).toNat) := by
  let h := bits (fun i => a (PresentedFrame.headerPin s i))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bits_at _ ⟨i,hi⟩,BitVec.getLsbD_ofNat]
  change (routineLane s ⟨i,hi⟩).read a = (_ && (h.extractLsb' 37 8).getLsbD i)
  rw [BitVec.getLsbD_extractLsb']
  by_cases low : i<8
  · simp only [routineLane,low,dif_pos,Source.read,hi,decide_true,Bool.true_and]
    exact (bits_at (fun i => a (PresentedFrame.headerPin s i)) ⟨37+i,by omega⟩).symm
  · simp [routineLane,low,Source.read]

theorem start_eq (s : PresentedFrame.Shape) (a : Frame (PresentedFrame.size s)) (b : Frame (DirectoryMachine.size (capacity s)))
    (h : Compute.Header) (pos : Nat)
    (field : (HeaderFacts.decode (bits fun i => a (PresentedFrame.headerPin s i))).map
      (fun hdr => (hdr,(bits fun i => a (PresentedFrame.directoryPin s i)).toNat)) = some (h,pos)) :
    let st := DirectoryMachine.state (capacity s) (seeded s a b)
    (st.word DirectoryMachine.banks).toNat=h.banks ∧ (st.word DirectoryMachine.routines).toNat=h.routines ∧
    (st.word DirectoryMachine.position).toNat=pos := by
  let hdr := bits (fun i => a (PresentedFrame.headerPin s i))
  unfold HeaderFacts.decode at field
  change (if hdr.getLsbD 36 then some _ else none).map _ = some (h,pos) at field
  split at field
  · cases field
    rw [seeded_state,bankWord,routineWord]
    have room : (hdr.extractLsb' 28 7).toNat<2^32 := by have := (hdr.extractLsb' 28 7).isLt; omega
    have fit : (hdr.extractLsb' 37 8).toNat<2^32 := by have := (hdr.extractLsb' 37 8).isLt; omega
    simp only [DirectoryFile.State.set,show DirectoryMachine.banks≠DirectoryMachine.routines by decide,
      show DirectoryMachine.position≠DirectoryMachine.routines by decide,show DirectoryMachine.position≠DirectoryMachine.banks by decide,if_false,if_true,
      BitVec.toNat_ofNat]
    exact ⟨Nat.mod_eq_of_lt room,Nat.mod_eq_of_lt fit,rfl⟩
  · contradiction

private theorem candidate_bound (item path script : List UInt8) (paid : Nat) (chosen : Candidate.Selected)
    (fits : item.length≤paid ∧ paid≤4000000)
    (selected : Candidate.spec item path script (FourHWire.decode ⟨item.toArray⟩ paid)=some chosen) :
    chosen.program.length ≤ min 4000000 (16*paid) := by
  unfold Candidate.spec at selected
  split at selected
  · cases selected; change item.length≤_; omega
  · cases expanded : FourHWire.decode ⟨item.toArray⟩ paid with
    | none => simp [expanded] at selected
    | some xs =>
      have cap := (FourHWire.decode_bounds expanded).2.2.2.1
      by_cases yes : CompiledMerkle.committed xs path script
      · simp [expanded,yes,guard,pure] at selected
        cases selected; exact cap
      · simp [expanded,yes,guard,failure] at selected

/-- Raw and expanded outputs both fit the static backing bound chosen
from the original serialized witness before authentication. -/
theorem capacity_eq (script stream item control : List UInt8) (annex : Option (List UInt8)) (e : ReleaseHost.Envelope)
    (valid : PresentedFrame.frame script stream item control annex=some e) :
    e.program.length≤capacity (PresentedFrame.shape script stream item control annex) := by
  rw [PresentedFrame.frame_eq,CompiledEnvelope.frame_eq] at valid
  let paid := Host.witnessSize ([stream,item,control] ++ annex.toList)
  let path := control.drop 1
  change (do
    guard (item.length ≤ paid ∧ paid≤Compute.blockLimit ∧ path.length%32=0 ∧ path.length≤4096 ∧
      control.headD 0=0xdb ∧ annex.all (fun (xs : List UInt8) => xs.headD 0 == 0x50))
    let c ← Candidate.spec item path script (FourHWire.decode ⟨item.toArray⟩ paid)
    let (hdr,_) ← Compute.readHeader (c.program.map UInt8.toFin)
    pure (ReleaseHost.Envelope.mk c.program stream c.leafHash annex paid hdr.declared))=some e at valid
  simp only [bind,Option.bind_eq_some_iff] at valid
  obtain ⟨_,marked,c,chosen,⟨hdr,rest⟩,_,done_⟩ := valid
  cases done_
  have bounds : item.length≤paid ∧ paid≤Compute.blockLimit := by
    unfold guard at marked
    split at marked
    · rename_i shape; exact ⟨shape.1,shape.2.1⟩
    · contradiction
  exact candidate_bound item path script paid c bounds chosen

private theorem copy_eq (s : PresentedFrame.Shape) (a : Frame (PresentedFrame.size s)) (b : Frame (DirectoryMachine.size (capacity s))) :
    run (copyInputs s) (Product.pack a b) = some (Product.pack a (seeded s a b)) :=
  groups a b (DirectoryMachine.bytes _) (DirectoryMachine.words _ DirectoryMachine.live)
    (DirectoryMachine.words _ DirectoryMachine.position) (DirectoryMachine.words _ DirectoryMachine.banks)
    (DirectoryMachine.words _ DirectoryMachine.routines)
    (byteLane s) (lengthLane s) (cursorLane s) (bankLane s) (routineLane s)

/-- The raw/4HALF selector and the directory share physical pins.
The external input contains only the original witness and spent script. -/
def body (s : PresentedFrame.Shape) : Body (size s) :=
  .seq ((source s).link (PresentedFrame.body s))
    (.branch ((source s).pin (PresentedFrame.headerPin s 36))
      (.seq (copyInputs s) ((directory s).link (DirectoryMachine.body (capacity s)))) .reject)

theorem body_eq (s : PresentedFrame.Shape) (a : Frame (PresentedFrame.size s)) (b : Frame (DirectoryMachine.size (capacity s))) :
    run (body s) (Product.pack a b) = (run (PresentedFrame.body s) a).bind (fun auth =>
      if auth (PresentedFrame.headerPin s 36) then
        (run (DirectoryMachine.body (capacity s)) (seeded s auth b)).map (Product.pack auth) else none) :=
  joined (PresentedFrame.body s) (PresentedFrame.headerPin s 36) (copyInputs s) (DirectoryMachine.body (capacity s))
    (seeded s) (copy_eq s) a b

theorem invalid_header (s : PresentedFrame.Shape) (a : Frame (PresentedFrame.size s))
    (b : Frame (DirectoryMachine.size (capacity s))) (g : Frame (PresentedFrame.size s))
    (ran : run (PresentedFrame.body s) a = some g) (bad : PresentedFrame.observe s g = none) :
    run (body s) (Product.pack a b) = none := by
  have validity := PresentedFrame.header_valid s g
  rw [bad] at validity
  rw [body_eq,ran,Option.bind_some,←validity]; rfl

end RegScript.NanoBase.PresentedDirectory
