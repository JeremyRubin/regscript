import RegScript.Nano.Presented.Frame

namespace RegScript.NanoBase.PresentedFrame
open CandidateProbe

private def before (s : Shape) (f : Frame (size s)) :=
  (Product.left (CandidateHeader.size s.candidate) (rows s*8)).get f

def programLengthPin (s : Shape) (i : Fin 64) : Fin (size s) :=
  (Product.left _ (rows s*8)).pin ((CandidateHeader.src s.candidate).pin (CandidateFrame.lengthPin s.candidate i))

def programBytePin (s : Shape) (i : Fin Auth.DecodedFrame.maximum) (j : Fin 8) : Fin (size s) :=
  (Product.left _ (rows s*8)).pin ((CandidateHeader.src s.candidate).pin (CandidateFrame.bytePin s.candidate i j))

def leafPin (s : Shape) (i : Fin 32) (j : Fin 8) : Fin (size s) :=
  (Product.left _ (rows s*8)).pin ((CandidateHeader.src s.candidate).pin (CandidateFrame.leafPin s.candidate i j))

/-- The byte immediately after the canonical header starts the directory. -/
def directoryPin (s : Shape) (i : Fin 32) : Fin (size s) :=
  (Product.left _ (rows s*8)).pin ((CandidateHeader.out s.candidate).pin ⟨i.val,by have := i.isLt; omega⟩)

def headerPin (s : Shape) (i : Fin 37) : Fin (size s) :=
  (Product.left _ (rows s*8)).pin ((CandidateHeader.out s.candidate).pin ⟨32+i.val,by have := i.isLt; omega⟩)

def streamPin (s : Shape) (i : Fin s.stream) (j : Fin 8) : Fin (size s) :=
  (Product.right (CandidateHeader.size s.candidate) _).pin
    (Compile.wire (⟨1+s.annex.getD 0+i.val,by have := i.isLt; unfold rows; omega⟩ : Fin (rows s)) j)

def annexPin (s : Shape) (i : Fin (s.annex.getD 0)) (j : Fin 8) : Fin (size s) :=
  (Product.right (CandidateHeader.size s.candidate) _).pin
    (Compile.wire (⟨1+i.val,by have := i.isLt; unfold rows; omega⟩ : Fin (rows s)) j)

private def selected (s : Shape) (f : Frame (size s)) :=
  CandidateFrame.selected s.candidate ((CandidateHeader.src s.candidate).get (before s f))

private theorem fields (s : Shape) (f : Frame (size s)) (e : ReleaseHost.Envelope)
    (ok : observe s f = some e) :
    e.program = (selected s f).program ∧ e.leaf = (selected s f).leafHash ∧
    e.stream = List.ofFn (fun i => octet f (streamPin s i)) ∧
    e.annex = (if s.annex.isSome then some (List.ofFn (fun i => octet f (annexPin s i))) else none) := by
  unfold observe at ok
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨c,hdr,off⟩,hc,finish⟩ := ok
  cases finish
  unfold CandidateHeader.observe at hc
  simp only [bind,Option.bind_eq_some_iff] at hc
  obtain ⟨⟨h,pos⟩,_,exact_⟩ := hc
  cases exact_
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem length_bit (s : Shape) (f : Frame (size s)) (e : ReleaseHost.Envelope) (ok : observe s f = some e) (i : Fin 64) :
    f (programLengthPin s i) = e.program.length.testBit i.val := by
  rw [(fields s f e ok).1]
  exact CandidateFrame.length_bit s.candidate ((CandidateHeader.src s.candidate).get (before s f)) i

theorem program_bit (s : Shape) (f : Frame (size s)) (e : ReleaseHost.Envelope) (ok : observe s f = some e)
    (i : Fin Auth.DecodedFrame.maximum) (j : Fin 8) (live : i.val < e.program.length) :
    f (programBytePin s i j) = e.program[i.val].toBitVec.getLsbD j.val := by
  have chosen := (fields s f e ok).1
  have bound : i.val < (selected s f).program.length := chosen ▸ live
  have ref := CandidateFrame.byte_bit s.candidate ((CandidateHeader.src s.candidate).get (before s f)) i j bound
  have source : (selected s f).program[i.val]! = e.program[i.val] := by
    rw [←chosen,getElem!_pos e.program i.val live]
  change f (programBytePin s i j) = ((selected s f).program[i.val]!).toBitVec.getLsbD j.val at ref
  rw [source] at ref
  exact ref

theorem leaf_bit (s : Shape) (f : Frame (size s)) (e : ReleaseHost.Envelope) (ok : observe s f = some e)
    (i : Fin 32) (j : Fin 8) : f (leafPin s i j) = (e.leaf[i.val]!).toBitVec.getLsbD j.val := by
  rw [(fields s f e ok).2.1]
  exact CandidateFrame.leaf_bit s.candidate ((CandidateHeader.src s.candidate).get (before s f)) i j

theorem stream_eq (s : Shape) (f : Frame (size s)) (e : ReleaseHost.Envelope) (ok : observe s f = some e) :
    List.ofFn (fun i => octet f (streamPin s i)) = e.stream := (fields s f e ok).2.2.1.symm

theorem annex_eq (s : Shape) (f : Frame (size s)) (e : ReleaseHost.Envelope) (ok : observe s f = some e) :
    (if s.annex.isSome then some (List.ofFn (fun i => octet f (annexPin s i))) else none) = e.annex :=
  (fields s f e ok).2.2.2.symm

theorem metadata (s : Shape) (f : Frame (size s)) :
    (HeaderFacts.decode (bits (fun i => f (headerPin s i)))).map
      (fun hdr => (hdr,(bits (fun i => f (directoryPin s i))).toNat)) =
      HeaderPorts.observe (CandidateHeader.out s.candidate) (before s f) := by
  let raw := bits ((CandidateHeader.out s.candidate).get (before s f))
  have slice_ (offset width : Nat) (fit : offset+width ≤ 69) :
      (raw.extractLsb' offset width) =
        bits fun (i : Fin width) => (CandidateHeader.out s.candidate).get (before s f)
          ⟨offset+i.val,by have := i.isLt; omega⟩ := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
    rw [bits_at _ ⟨i,hi⟩]
    exact bits_at _ ⟨_,by omega⟩
  have hdr := slice_ 32 37 (by decide)
  have pos := slice_ 0 32 (by decide)
  unfold HeaderPorts.observe
  change _ = (HeaderFacts.decode (raw.extractLsb' 32 37)).map (fun h => (h,(raw.extractLsb' 0 32).toNat))
  rw [hdr,pos]
  rfl

/-- A fused consumer must test this bit before using any header fields.
The original envelope observer rejects exactly when it is false. -/
theorem header_valid (s : Shape) (f : Frame (size s)) :
    (observe s f).isSome = f (headerPin s 36) := by
  have data := metadata s f
  let candidate := (Product.left (CandidateHeader.size s.candidate) (rows s*8)).get f
  let fields_ := HeaderPorts.observe (CandidateHeader.out s.candidate) candidate
  change _ = fields_ at data
  have has : (observe s f).isSome = fields_.isSome := by
    unfold observe CandidateHeader.observe
    change (((fields_.bind _).bind _).isSome) = _
    cases fields_ with | none => rfl | some pair => obtain ⟨h,p⟩ := pair; rfl
  rw [has,←data,Option.isSome_map,HeaderFacts.decode]
  rw [show (bits (fun i => f (headerPin s i))).getLsbD 36 = f (headerPin s 36) from
    bits_at (fun i => f (headerPin s i)) ⟨36,by decide⟩]
  cases f (headerPin s 36) <;> rfl

end RegScript.NanoBase.PresentedFrame
