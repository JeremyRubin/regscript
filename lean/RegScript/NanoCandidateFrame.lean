import RegScript.NanoCandidateRaw
import RegScript.NanoSizedProbe

namespace RegScript.NanoBase.CandidateFrame
open Auth CandidateProbe CandidatePorts CompiledMerkle

private def rawExpr (s : CandidatePorts.Shape) := CandidateProbe.expr (raw s).length (path s).length (script s).length
private def rawWork (s : CandidatePorts.Shape) := (Circuit.wordProgram (rawExpr s)).size
private def sizedWork (s : CandidatePorts.Shape) := (Circuit.wordProgram (SizedProbe.expr s)).size

/-- The two authentication branches share scratch. Cache the exact size
once per public shape, since it requires bit-blasting both commitments. -/
structure Shape extends CandidatePorts.Shape where
  scratchSize : Thunk Nat
  scratchSize_eq : scratchSize.get=max (rawWork toShape) (sizedWork toShape)

instance : Coe Shape CandidatePorts.Shape := ⟨Shape.toShape⟩

def prepareShape (s : CandidatePorts.Shape) : Shape := ⟨s,Thunk.mk (fun _ => max (rawWork s) (sizedWork s)),rfl⟩

@[simp] theorem prepare_base (s : CandidatePorts.Shape) : (prepareShape s).toShape=s := rfl

private def work (s : Shape) := s.scratchSize.get
private theorem work_eq (s : Shape) : work s=max (rawWork s) (sizedWork s) := s.scratchSize_eq
def size (s : Shape) := args s + work s + 264

def src (s : Shape) : Layout (args s) (size s) := Layout.slice 0 (by unfold size; omega)
private def rawScratch (s : Shape) : Layout (rawWork s) (size s) := Layout.slice (args s) (by unfold size;rw [work_eq];omega)
private def sizedScratch (s : Shape) : Layout (sizedWork s) (size s) := Layout.slice (args s) (by unfold size;rw [work_eq];omega)
def receipt (s : Shape) : Layout 264 (size s) := Layout.slice (args s+work s) (Nat.le_refl _)

def lengthPin (s : Shape) (i : Fin 64) := (src s).pin ((decoder s).pin (DecodedFrame.lengthPin s.item i))
def bytePin (s : Shape) (i : Fin DecodedFrame.maximum) (j : Fin 8) := (src s).pin ((decoder s).pin (DecodedFrame.bytePin s.item i j))
def leafPin (s : Shape) (i : Fin 32) (j : Fin 8) := (receipt s).pin ⟨8*(i.val+1)+j.val,by have := i.isLt; have := j.isLt; omega⟩

private def localFrame (s : Shape) (f : Frame (size s)) := (decoder s).get ((src s).get f)

def selected (s : Shape) (f : Frame (size s)) : Candidate.Selected :=
  ⟨DecodedFrame.output s.item (localFrame s f), (observe (receipt s) f).drop 1⟩

private theorem off {a b n m w : Nat} (ha : a+n ≤ w) (hb : b+m ≤ w) (sep : a+n≤b ∨ b+m≤a) (i : Fin m) :
    (Layout.slice a ha).localPin ((Layout.slice b hb).pin i) = none := by
  have := i.isLt; simp [Layout.slice]; omega

private def localBody (s : Shape) (b : Body (DecodedFrame.size s.item)) : Body (size s) :=
  (src s).link ((decoder s).link b)

private def putLocal (s : Shape) (f : Frame (size s)) (g : Frame (DecodedFrame.size s.item)) :=
  (src s).put f ((decoder s).put ((src s).get f) g)

private theorem localBody_eq (s : Shape) (b : Body (DecodedFrame.size s.item)) (f : Frame (size s)) :
    run (localBody s b) f = (run b (localFrame s f)).map (putLocal s f) := by
  simp only [localBody,Layout.link_eq,Option.map_map]; rfl

private theorem local_put (s : Shape) (f : Frame (size s)) (g : Frame (DecodedFrame.size s.item)) :
    localFrame s (putLocal s f g) = g := by simp [localFrame,putLocal]

private theorem observe_put (s : Shape) (f : Frame (size s)) (g : Frame (DecodedFrame.size s.item)) :
    observe (receipt s) (putLocal s f g) = observe (receipt s) f := by
  unfold observe putLocal
  rw [Stream.elsewhere (src s) (receipt s) (fun i => off _ _ (.inl (by omega)) i)]

private def dataOf {s : Shape} (q : List (BytePins (args s))) (f : Frame (size s)) := q.map (octet ((src s).get f))

private theorem bytes_put (s : Shape) (r : Layout (8*n) (args s))
    (offDecoder : ∀ i, (decoder s).localPin (r.pin i) = none) (f : Frame (size s)) (g : Frame (DecodedFrame.size s.item)) :
    dataOf (s := s) (List.ofFn (atByte r)) (putLocal s f g) = dataOf (List.ofFn (atByte r)) f := by
  simp only [dataOf,putLocal,Layout.get_put,List.map_ofFn]
  congr 1; funext i
  change octet (r.get ((decoder s).put ((src s).get f) g)) (fun j => ⟨8*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩) = _
  rw [Stream.elsewhere _ _ offDecoder]; rfl

private def rawProbe (s : Shape) := CandidateProbe.body (raw s) (path s) (script s) (src s) (rawScratch s) (receipt s)
private def expansion (s : Shape) : Body (size s) :=
  .seq (localBody s (DecodedFrame.body s.item)) (.seq
    (SizedProbe.body s (src s) (sizedScratch s) (receipt s))
    (.branch ((receipt s).pin 0) .skip .reject))

private def choose (s : Shape) (fit : s.item ≤ DecodedFrame.maximum) : Body (size s) :=
  .seq (rawProbe s) (.branch ((receipt s).pin 0)
    (localBody s (CandidateRaw.body s.item fit)) (expansion s))

private def paidPins (s : Shape) := (List.finRange 22).reverse.map fun i =>
  (src s).pin ((decoder s).pin ((DecodedFrame.physical s.item).pin i))

/-- The raw branch authenticates first. Only its mismatch enters the
compressed parser; only a successful parse enters the live-length hash.
Both successes publish the same physical output rows and leaf bits. -/
def body (s : Shape) : Body (size s) :=
  Compile.selectRows (min s.witnessLimit DecodedFrame.maximum+1) (fun paid =>
    if h : s.item ≤ paid ∧ s.item ≤ DecodedFrame.maximum then choose s h.2 else .reject) (paidPins s) 0

private def wireItem (s : Shape) (f : Frame (size s)) : ByteArray :=
  ⟨(dataOf (raw s) f).toArray⟩

private theorem decoded (s : Shape) (f : Frame (size s)) (paid : Nat)
    (budget : DecodedFrame.amount s.item (localFrame s f) = min paid 4000001) :
    (run (DecodedFrame.body s.item) (localFrame s f)).map (DecodedFrame.output s.item) =
      FourHWire.decode (wireItem s f) paid := by
  let bs := wireItem s f
  have shape : bs.size=s.item := by simp [bs,wireItem,ByteArray.size,dataOf]
  have adapt (n : Nat) (size_eq : bs.size = n) (g : Frame (DecodedFrame.size n))
      (input : ∀ i, g ((DecodedFrame.raw n).pin i) = Symbol.bitAt bs i.val)
      (money : DecodedFrame.amount n g = min paid 4000001) :
      (run (DecodedFrame.body n) g).map (DecodedFrame.output n) = FourHWire.decode bs paid := by
    subst n; exact DecodedFrame.body_eq bs paid g input money
  exact adapt _ shape _ (input_bit s ((src s).get f)) budget

private theorem sized_eq (s : Shape) (f : Frame (size s))
    (fits : DecodedFrame.length s.item (localFrame s f) ≤ capacity s) :
    (run (.seq (SizedProbe.body s (src s) (sizedScratch s) (receipt s))
      (.branch ((receipt s).pin 0) .skip .reject)) f).map (selected s) =
      let prog := DecodedFrame.output s.item (localFrame s f)
      if committed prog (dataOf (path s) f) (dataOf (script s) f) then some ⟨prog,Candidate.tapLeaf prog⟩ else none := by
  obtain ⟨g,ran,val,rest⟩ := SizedProbe.body_eq s (src s) (sizedScratch s) (receipt s) f
    (fun i => off _ _ (.inr (by omega)) i)
    (fun i => off _ _ (.inr (by change args s+sizedWork s ≤ args s+work s; rw [work_eq];omega)) i) fits
  have kept : (src s).get g = (src s).get f := by
    funext i; apply rest
    · exact off _ _ (.inr (by omega)) _
    · exact off _ _ (.inr (by omega)) _
  have tag := tag_eq _ _ _ _ _ val
  rw [run,ran,Option.bind_some,run,tag]
  dsimp only [dataOf,localFrame]
  split
  · rename_i ok; simp only [run,Option.map_some,selected,localFrame,kept,val,result,List.drop_succ_cons,List.drop_zero,ok,if_true]
  · rename_i failed; simp only [run,Option.map_none]; exact (if_neg failed).symm

private theorem expansion_eq (s : Shape) (f : Frame (size s)) (paid : Nat) (bound : paid ≤ s.witnessLimit)
    (budget : DecodedFrame.amount s.item (localFrame s f) = min paid 4000001) :
    (run (expansion s) f).map (selected s) = (FourHWire.decode (wireItem s f) paid).bind (fun prog =>
      if committed prog (dataOf (path s) f) (dataOf (script s) f) then some ⟨prog,Candidate.tapLeaf prog⟩ else none) := by
  have equation := decoded s f paid budget
  rw [expansion,run,localBody_eq]
  cases hd : run (DecodedFrame.body s.item) (localFrame s f) with
  | none => simp only [hd,Option.map_none] at equation; rw [←equation]; rfl
  | some localOut =>
    simp only [hd,Option.map_some] at equation
    have cap := (FourHWire.decode_bounds equation.symm).2.2.2.1
    rw [DecodedFrame.output_length] at cap
    have fits : DecodedFrame.length s.item localOut ≤ capacity s := by
      unfold capacity DecodedFrame.maximum; omega
    have p := bytes_put s (pathRegion s) (fun i => off _ _ (.inl (by omega)) i) f localOut
    have k := bytes_put s (scriptRegion s) (fun i => off _ _ (.inl (by omega)) i) f localOut
    rw [←equation,Option.bind_some,Option.map_some,Option.bind_some,sized_eq _ _ (by rwa [local_put]),local_put]
    change dataOf (path s) _ = dataOf (path s) _ at p
    change dataOf (script s) _ = dataOf (script s) _ at k
    rw [p,k]

private theorem choose_eq (s : Shape) (fit : s.item ≤ DecodedFrame.maximum) (f : Frame (size s))
    (paid : Nat) (bound : paid ≤ s.witnessLimit)
    (budget : DecodedFrame.amount s.item (localFrame s f) = min paid 4000001) :
    (run (choose s fit) f).map (selected s) = Candidate.spec (dataOf (raw s) f)
      (dataOf (path s) f) (dataOf (script s) f) (FourHWire.decode (wireItem s f) paid) := by
  obtain ⟨g,ran,val,rest⟩ := CandidateProbe.body_eq (raw s) (path s) (script s) (src s)
    (rawScratch s) (receipt s) f (fun i => off _ _ (.inr (by omega)) i)
    (fun i => off _ _ (.inr (by change args s+rawWork s ≤ args s+work s; rw [work_eq];omega)) i)
  have kept : (src s).get g = (src s).get f := by
    funext i; apply rest
    · exact off _ _ (.inr (by omega)) _
    · exact off _ _ (.inr (by omega)) _
  have localKept : localFrame s g = localFrame s f := congrArg (decoder s).get kept
  have dataKept (q : List (BytePins (args s))) : dataOf q g = dataOf q f := by simp only [dataOf,kept]
  have tag := tag_eq _ _ _ _ _ val
  change g ((receipt s).pin 0) = committed (dataOf (raw s) f) (dataOf (path s) f) (dataOf (script s) f) at tag
  unfold choose rawProbe
  rw [run,ran,Option.bind_some,run,tag,Candidate.spec]
  cases ok : committed (dataOf (raw s) f) (dataOf (path s) f) (dataOf (script s) f) with
  | true =>
    simp only [if_true]
    obtain ⟨h,done_,rawOut⟩ := CandidateRaw.body_eq s.item fit (localFrame s g)
    rw [localBody_eq,done_,Option.map_some,Option.map_some]
    unfold selected
    rw [local_put,observe_put,val,rawOut,localKept]
    have content : List.ofFn (fun i => octet (localFrame s f) (atByte (DecodedFrame.raw s.item) i)) = dataOf (raw s) f := by
      unfold dataOf raw; rw [List.map_ofFn]; rfl
    rw [content]; rfl
  | false =>
    simp only [Bool.false_eq_true,if_false]
    rw [expansion_eq s g paid bound (by rwa [localKept]),dataKept,dataKept]
    have same : wireItem s g = wireItem s f := by simp only [wireItem,dataKept]
    rw [same]
    cases FourHWire.decode (wireItem s f) paid with
    | none => rfl
    | some p => cases yes : committed p (dataOf (path s) f) (dataOf (script s) f) <;> simp [yes,guard,failure]

def programInput (s : Shape) (f : Frame (size s)) := dataOf (raw s) f
def pathInput (s : Shape) (f : Frame (size s)) := dataOf (path s) f
def scriptInput (s : Shape) (f : Frame (size s)) := dataOf (script s) f
def amount (s : Shape) (f : Frame (size s)) := DecodedFrame.amount s.item (localFrame s f)

theorem body_eq (s : Shape) (f : Frame (size s)) (paid : Nat) (bound : paid ≤ s.witnessLimit)
    (budget : amount s f = min paid 4000001) :
    (run (body s) f).map (selected s) =
      if s.item ≤ paid ∧ paid ≤ DecodedFrame.maximum then Candidate.spec (programInput s f)
        (pathInput s f) (scriptInput s f) (FourHWire.decode ⟨(programInput s f).toArray⟩ paid) else none := by
  have read : address (paidPins s) 0 f = amount s f := by
    simp only [amount,DecodedFrame.amount,address,paidPins,List.foldl_map,localFrame,Layout.get]
  rw [body,Compile.selectRows_eq,read,budget]
  change DecodedFrame.amount s.item (localFrame s f) = _ at budget
  by_cases valid : s.item ≤ paid ∧ paid ≤ DecodedFrame.maximum
  · have charge : min paid 4000001 = paid := Nat.min_eq_left (by unfold DecodedFrame.maximum at valid; omega)
    rw [charge,if_pos (by omega),dif_pos (show s.item ≤ paid ∧ s.item ≤ DecodedFrame.maximum by omega),if_pos valid]
    exact choose_eq s _ f paid bound budget
  · rw [if_neg valid]
    by_cases high : paid ≤ DecodedFrame.maximum
    · have charge : min paid 4000001 = paid := Nat.min_eq_left (by unfold DecodedFrame.maximum at high; omega)
      rw [charge,if_pos (by omega),dif_neg (by omega)]; rfl
    · have over : ¬ min paid 4000001 < min s.witnessLimit DecodedFrame.maximum+1 := by unfold DecodedFrame.maximum at *; omega
      rw [if_neg over]; rfl

theorem length_bit (s : Shape) (f : Frame (size s)) (i : Fin 64) :
    f (lengthPin s i) = (selected s f).program.length.testBit i.val := by
  change _ = (DecodedFrame.output s.item (localFrame s f)).length.testBit i.val
  rw [DecodedFrame.output_length]
  exact CandidatePorts.length_bit s ((src s).get f) i

theorem byte_bit (s : Shape) (f : Frame (size s)) (i : Fin DecodedFrame.maximum) (j : Fin 8)
    (live : i.val < (selected s f).program.length) :
    f (bytePin s i j) = ((selected s f).program[i.val]!).toBitVec.getLsbD j.val := by
  change _ = ((DecodedFrame.output s.item (localFrame s f))[i.val]!).toBitVec.getLsbD j.val
  rw [DecodedFrame.output_byte _ _ i (by simpa [selected,DecodedFrame.output_length] using live),DecodedFrame.byte_bit]
  rfl

@[simp] theorem leaf_width (s : Shape) (f : Frame (size s)) : (selected s f).leafHash.length = 32 := by
  simp [selected,observe,ByteOutput.read]

theorem leaf_bit (s : Shape) (f : Frame (size s)) (i : Fin 32) (j : Fin 8) :
    f (leafPin s i j) = ((selected s f).leafHash[i.val]!).toBitVec.getLsbD j.val := by
  have idx : i.val+1 < 33 := by have := i.isLt; omega
  have a := observe_at (receipt s) f ⟨_,idx⟩ j
  have live : i.val < (selected s f).leafHash.length := by simp
  have width : i.val+1 < (observe (receipt s) f).length := by simp [observe,ByteOutput.read,idx]
  rw [getElem!_pos (observe (receipt s) f) (i.val+1) width] at a
  rw [getElem!_pos (selected s f).leafHash i.val live]
  simp only [selected,List.getElem_drop]
  simp only [leafPin,Layout.get,Nat.add_comm 1 i.val] at *
  exact a.symm

end RegScript.NanoBase.CandidateFrame
