import RegScript.Nano.Admission.CandidateHeader
import RegScript.Nano.Admission.CandidateInput
import RegScript.Nano.Admission.Envelope
import RegScript.Nano.Circuit.Product
import RegScript.Nano.Admission.Entry

namespace RegScript.NanoBase.PresentedFrame
open CandidateProbe

/-- The public extents choose the frame layout. The control marker, annex
and stream bytes occupy their own live rows alongside the candidate. -/
structure Shape where
  candidate : CandidateFrame.Shape
  stream : Nat
  annex : Option Nat
  admissionSize : Thunk Nat
  admissionSize_eq : admissionSize.get=EntryProgram.fundedSize ⟨stream,candidate.item,candidate.siblings+1,annex⟩

def rows (s : Shape) := 1+s.annex.getD 0+s.stream
def size (s : Shape) := CandidateHeader.size s.candidate + rows s*8

private def payload (s : Shape) := Product.left (CandidateHeader.size s.candidate) (rows s*8)
private def extra (s : Shape) := Product.right (CandidateHeader.size s.candidate) (rows s*8)

private def ctrl (s : Shape) : Fin (rows s) := ⟨0,by unfold rows; omega⟩
private def marker (s : Shape) (room : 0 < s.annex.getD 0) : Fin (rows s) := ⟨1,by unfold rows; omega⟩

private def expect (r : Fin k) (tag : UInt8) : List (Fin 8) → Body (k*8)
  | [] => .skip
  | i::is => if tag.toBitVec.getLsbD i.val then .branch (Compile.wire r i) (expect r tag is) .reject
    else .branch (Compile.wire r i) .reject (expect r tag is)

private theorem expect_eq (f : Frame (k*8)) (r : Fin k) (tag : UInt8) (is : List (Fin 8)) :
    run (expect r tag is) f =
      if ∀ i ∈ is, f (Compile.wire r i) = tag.toBitVec.getLsbD i.val then some f else none := by
  induction is with
  | nil => simp [expect,run]
  | cons i xs ih =>
    rw [expect]
    cases x : tag.toBitVec.getLsbD i.val <;> cases y : f (Compile.wire r i) <;>
      simp only [x,y,run,if_true,if_false,Bool.false_eq_true,ih,List.forall_mem_cons,true_and,false_and] <;> simp

private theorem match_eq (f : Frame (k*8)) (r : Fin k) (tag : UInt8) :
    run (expect r tag (List.finRange 8)) f = if octet f (Compile.wire r)=tag then some f else none := by
  rw [expect_eq]
  have chk : (∀ i ∈ List.finRange 8, f (Compile.wire r i) = tag.toBitVec.getLsbD i.val) ↔
      octet f (Compile.wire r) = tag := by
    constructor
    · intro h
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [octet_at f _ ⟨i,hi⟩]; exact h _ (List.mem_finRange _)
    · rintro h i _
      rw [←octet_at f _ i,h]
  simp only [chk]

private def check (s : Shape) : Body (rows s*8) :=
  if s.candidate.siblings%32 = 0 ∧ s.candidate.siblings ≤ 4096 then
    .seq (expect (ctrl s) 0xdb (List.finRange 8))
      (if s.annex.isSome then if w : 0<s.annex.getD 0 then expect (marker s w) 0x50 (List.finRange 8) else .reject
       else .skip)
  else .reject

def body (s : Shape) : Body (size s) :=
  .seq ((extra s).link (check s)) ((payload s).link (CandidateHeader.body s.candidate))

def forWidth (scriptLength : Nat) (stream item control : Bytes) (annex : Option Bytes) : Shape :=
  let paid := Host.witnessSize ([stream,item,control] ++ annex.toList)
  let candidate := CandidateFrame.forWidth item (control.drop 1) scriptLength paid
  let lengths := annex.map List.length
  let admission := Thunk.mk fun _ => EntryProgram.fundedSize ⟨stream.length,candidate.item,candidate.siblings+1,lengths⟩
  ⟨candidate,stream.length,lengths,admission,rfl⟩

def shape (script stream item control : Bytes) (annex : Option Bytes) : Shape :=
  forWidth script.length stream item control annex

private def more (stream control : Bytes) (annex : Option Bytes) :=
  control.headD 0 :: (annex.getD [] ++ stream)

private def file (s : Shape) (bs : Bytes) : Frame (rows s*8) :=
  Compile.pack (fun r i => (bs[r.val]?.getD 0).toBitVec.getLsbD i.val)

private theorem octet_file (s : Shape) (bs : Bytes) (r : Fin (rows s)) :
    octet (file s bs) (Compile.wire r) = bs[r.val]?.getD 0 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [octet_at _ _ ⟨i,hi⟩]
  exact congrFun (congrFun (Compile.view_pack (fun r i => (bs[r.val]?.getD 0).toBitVec.getLsbD i.val)) r) ⟨i,hi⟩

def inputWith (scriptLength : Nat) (script : Frame (8*scriptLength)) (stream item control : Bytes) (annex : Option Bytes) :=
  let s := forWidth scriptLength stream item control annex
  let ptr := CandidateFrame.encodeWith item (control.drop 1) scriptLength script s.candidate.witnessLimit s.candidate.witnessLimit
  Product.pack ((CandidateHeader.src s.candidate).put (fun _ => false) ptr) (file s (more stream control annex))

def input (script stream item control : Bytes) (annex : Option Bytes) :=
  inputWith script.length (fun q => Auth.Symbol.bitAt ⟨script.toArray⟩ q.val) stream item control annex

private def annexRow (s : Shape) (i : Fin (s.annex.getD 0)) : Fin (rows s) := ⟨1+i.val,by have := i.isLt; unfold rows; omega⟩
private def streamRow (s : Shape) (i : Fin s.stream) : Fin (rows s) := ⟨1+s.annex.getD 0+i.val,by have := i.isLt; unfold rows; omega⟩

private def snapshot (s : Shape) (f : Frame (rows s*8)) :=
  let bytes := fun r => octet f (Compile.wire r)
  (List.ofFn fun i => bytes (streamRow s i),
    if s.annex.isSome then some (List.ofFn fun i => bytes (annexRow s i)) else none)

private theorem snapshot_eq (script stream item control : Bytes) (annex : Option Bytes) :
    let s := shape script stream item control annex
    snapshot s (file s (more stream control annex)) = (stream,annex) := by
  let s := shape script stream item control annex
  have streamSize : s.stream = stream.length := rfl
  have annexSize : s.annex.getD 0 = (annex.getD []).length := by cases annex <;> rfl
  have endRow (i : Fin s.stream) : (more stream control annex)[(streamRow s i).val]?.getD 0 = stream[i.val] := by
    change (_::(annex.getD [] ++ stream))[1+s.annex.getD 0+i.val]?.getD 0 = _
    rw [show 1+s.annex.getD 0+i.val = (s.annex.getD 0+i.val)+1 by omega,List.getElem?_cons_succ,
      List.getElem?_append_right (by omega),annexSize,Nat.add_sub_cancel_left,
      getElem?_pos stream i.val (show i.val < stream.length from i.isLt)]
    rfl
  have streamOut : (List.ofFn fun i => octet (file s (more stream control annex)) (Compile.wire (streamRow s i))) = stream := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using streamSize
    · intro i hi hi'; rw [List.getElem_ofFn,octet_file,endRow]
  change snapshot s (file s (more stream control annex)) = _
  unfold snapshot
  dsimp only
  rw [streamOut]
  cases annex with
  | none => rfl
  | some a =>
    have yes : s.annex.isSome = true := rfl
    simp only [yes,if_true]
    congr 2
    apply List.ext_getElem
    · simp only [List.length_ofFn]; exact annexSize
    · intro i hi hi'
      rw [List.getElem_ofFn,octet_file]
      change (_ :: (a++stream))[1+i]?.getD 0 = a[i]
      rw [Nat.add_comm,List.getElem?_cons_succ,List.getElem?_append_left hi',getElem?_pos a i hi']
      rfl

private abbrev markers (control : Bytes) (annex : Option Bytes) :=
  (control.drop 1).length%32 = 0 ∧ (control.drop 1).length ≤ 4096 ∧
    control.headD 0 = 0xdb ∧ annex.all (fun xs => xs.headD 0 == 0x50)

private theorem check_input (script stream item control : Bytes) (annex : Option Bytes) :
    let s := shape script stream item control annex
    let f := file s (more stream control annex)
    run (check s) f = if markers control annex then some f else none := by
  let s := shape script stream item control annex
  let f := file s (more stream control annex)
  have path : s.candidate.siblings = (control.drop 1).length := rfl
  have headTag : octet f (Compile.wire (ctrl s)) = control.headD 0 := by rw [show f = _ from rfl,octet_file]; rfl
  change run (check s) f = _
  unfold check markers
  rw [path]
  by_cases ok : (control.drop 1).length%32=0 ∧ (control.drop 1).length≤4096
  · rw [if_pos ok,run,match_eq,headTag]
    by_cases good : control.headD 0=0xdb
    · rw [if_pos good,Option.bind_some]
      simp only [ok.1,ok.2,good,true_and]
      cases annex with
      | none => rfl
      | some a =>
        have present : s.annex.isSome = true := rfl
        have ax : s.annex.getD 0=a.length := rfl
        rw [if_pos present]
        cases a with
        | nil => rw [dif_neg (by rw [ax]; decide)]; rfl
        | cons x xs =>
          have room : 0<s.annex.getD 0 := by rw [ax]; simp
          have mark : octet f (Compile.wire (marker s room)) = x := by rw [show f = _ from rfl,octet_file]; rfl
          rw [dif_pos room,match_eq,mark]
          change (if x = 0x50 then some f else none) = (if (x==0x50) then some f else none)
          by_cases eq : x = 0x50 <;> simp [eq]
    · simp only [good,if_false,Option.bind_none,false_and,and_false]
  · have fail : ¬((control.drop 1).length%32=0 ∧ (control.drop 1).length≤4096 ∧
        control.headD 0=0xdb ∧ annex.all (fun xs => xs.headD 0 == 0x50)) := fun h => ok ⟨h.1,h.2.1⟩
    rw [if_neg ok,if_neg fail]; rfl

def observe (s : Shape) (f : Frame (size s)) : Option ReleaseHost.Envelope := do
  let (c,hdr,_) ← CandidateHeader.observe s.candidate ((payload s).get f)
  let (stream,annex) := snapshot s ((extra s).get f)
  return ⟨c.program,stream,c.leafHash,annex,s.candidate.witnessLimit,hdr.declared⟩

def frame (script stream item control : Bytes) (annex : Option Bytes) :=
  let s := shape script stream item control annex
  (run (body s) (input script stream item control annex)).bind (observe s)

def controlByte (s : Shape) (i : Fin 8) := (extra s).pin (Compile.wire (ctrl s) i)

private theorem keepsRight (a : Body n) (b : Body m) (x : Frame n) (y : Frame m) (g : Frame (n+m))
    (accepted : Prop) [Decidable accepted] (test : run b y=if accepted then some y else none)
    (ok : run (((Product.right n m).link b).seq ((Product.left n m).link a)) (Product.pack x y)=some g) :
    (Product.right n m).get g=y := by
  rw [run,Product.run_right,test] at ok
  by_cases yes : accepted
  · rw [if_pos yes,Option.map_some,Option.bind_some,Product.run_left] at ok
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact Product.right_get ..
  · simp [yes] at ok

/-- Authentication leaves the control marker, annex and stream in their
original wire rows on either successful presentation. -/
theorem channels (script stream item control : Bytes) (annex : Option Bytes)
    (g : Frame (size (shape script stream item control annex)))
    (ok : run (body (shape script stream item control annex)) (input script stream item control annex)=some g) :
    let s := shape script stream item control annex
    octet g (controlByte s)=control.headD 0 ∧
      ∀ (i : Fin (s.annex.getD 0)), octet g (fun j => (extra s).pin (Compile.wire (annexRow s i) j)) =
        (annex.getD [])[i.val]?.getD 0 := by
  let s := shape script stream item control annex
  let ext := file s (more stream control annex)
  let paid := Host.witnessSize ([stream,item,control]++annex.toList)
  let cand : Frame (CandidateFrame.size s.candidate) := CandidateFrame.encode item (control.drop 1) script paid paid
  let init := (CandidateHeader.src s.candidate).put (fun _ => false) cand
  have kept : (extra s).get g=ext := keepsRight (CandidateHeader.body s.candidate) (check s)
    init ext g (markers control annex) (check_input script stream item control annex) ok
  have row (r : Fin (rows s)) : octet g (fun j => (extra s).pin (Compile.wire r j)) =
      (more stream control annex)[r.val]?.getD 0 := by
    exact (congrArg (fun f => octet f (Compile.wire r)) kept).trans (octet_file s _ r)
  refine ⟨row (ctrl s),?_⟩
  intro i
  apply (row (annexRow s i)).trans
  change (control.headD 0::(annex.getD [] ++ stream))[1+i.val]?.getD 0=_
  have fit : i.val<(annex.getD []).length := by
    have length : s.annex.getD 0=(annex.getD []).length := by cases annex <;> rfl
    exact length ▸ i.isLt
  rw [Nat.add_comm 1 i.val,List.getElem?_cons_succ,List.getElem?_append_left fit]

private def assemble (stream : Bytes) (annex : Option Bytes) (paid : Nat)
    (v : Candidate.Selected × Compute.Header × Nat) : ReleaseHost.Envelope :=
  ⟨v.1.program,stream,v.1.leafHash,annex,paid,v.2.1.declared⟩

private theorem project (s : Shape) (g : Frame (CandidateHeader.size s.candidate))
    (external : Frame (rows s*8)) :
    observe s (Product.pack g external) = (CandidateHeader.observe s.candidate g).map
      (assemble (snapshot s external).1 (snapshot s external).2 s.candidate.witnessLimit) := by
  simp only [observe,payload,extra,Product.left_get,Product.right_get]
  cases CandidateHeader.observe s.candidate g <;> rfl

private theorem addChannels (res : Option α) (put : α → β) (read : β → Option γ)
    (observe : α → Option δ) (emit : δ → γ) (proj : ∀ g, read (put g) = (observe g).map emit) :
    (res.map put).bind read = (res.bind observe).map emit := by
  cases res with
  | none => rfl
  | some g => exact proj g

theorem frame_eq (script stream item control : Bytes) (annex : Option Bytes) :
    frame script stream item control annex = CompiledEnvelope.frame FourHWire.decode script stream item control annex := by
  let s := shape script stream item control annex
  let path := control.drop 1
  let paid := Host.witnessSize ([stream,item,control]++annex.toList)
  let cand : Frame (CandidateFrame.size s.candidate) := CandidateFrame.encode item path script paid paid
  let init : Frame (CandidateHeader.size s.candidate) := (CandidateHeader.src s.candidate).put (fun _ => false) cand
  let ext := file s (more stream control annex)
  have limit : s.candidate.witnessLimit=paid := rfl
  have amount : CandidateFrame.amount s.candidate cand = min paid 4000001 := (CandidateFrame.encode_eq item path script paid paid).2.2.2
  have budget : CandidateFrame.amount s.candidate ((CandidateHeader.src s.candidate).get init) = min paid 4000001 :=
    by dsimp only [init]; rw [Layout.get_put]; exact amount
  have identify := CandidateHeader.body_eq s.candidate init paid (Nat.le_of_eq limit.symm) budget
  have packet : (run (CandidateFrame.body s.candidate) ((CandidateHeader.src s.candidate).get init)).map
      (CandidateFrame.selected s.candidate) = CandidateFrame.evaluate item path script paid := by
    dsimp only [init]; rw [Layout.get_put]; rfl
  rw [packet,CandidateFrame.evaluate_eq] at identify
  have marks : run (check s) ext = if markers control annex then some ext else none := check_input ..
  have channels : snapshot s ext = (stream,annex) := snapshot_eq ..
  rw [CompiledEnvelope.frame_eq]
  change (run (.seq ((extra s).link (check s)) ((payload s).link (CandidateHeader.body s.candidate)))
    (Product.pack init ext)).bind (observe s) = _
  rw [run,show run ((extra s).link (check s)) (Product.pack init ext) =
      (run (check s) ext).map (Product.pack init) from Product.run_right ..,marks]
  by_cases marked : markers control annex
  · rw [if_pos marked,Option.map_some,Option.bind_some,show run ((payload s).link (CandidateHeader.body s.candidate))
        (Product.pack init ext) = (run (CandidateHeader.body s.candidate) init).map (fun g => Product.pack g ext) from Product.run_left ..]
    have projectAll : (fun g => observe s (Product.pack g ext)) =
        fun g => (CandidateHeader.observe s.candidate g).map (assemble stream annex paid) := by
      funext g; rw [project,channels,limit]
    have projectOne (g) := congrFun projectAll g
    rw [addChannels (run (CandidateHeader.body s.candidate) init) (fun g => Product.pack g ext)
      (observe s) (CandidateHeader.observe s.candidate) (assemble stream annex paid) projectOne,identify]
    change _ = (do
      guard (item.length≤paid ∧ paid≤Compute.blockLimit ∧ path.length%32=0 ∧ path.length≤4096 ∧
        control.headD 0=0xdb ∧ annex.all (fun (xs : Bytes) => xs.headD 0==0x50))
      let c ← Candidate.spec item path script (FourHWire.decode ⟨item.toArray⟩ paid)
      let (hdr,_) ← Compute.readHeader (c.program.map UInt8.toFin)
      return (⟨c.program,stream,c.leafHash,annex,paid,hdr.declared⟩ : ReleaseHost.Envelope))
    by_cases fit : item.length≤paid ∧ paid≤Compute.blockLimit
    · have accept : item.length≤paid ∧ paid≤Compute.blockLimit ∧ path.length%32=0 ∧ path.length≤4096 ∧
          control.headD 0=0xdb ∧ annex.all (fun (xs : Bytes) => xs.headD 0==0x50) := ⟨fit.1,fit.2,marked⟩
      rw [if_pos (show item.length≤paid ∧ paid≤Auth.DecodedFrame.maximum from fit)]
      have passed : (guard (f:=Option) (item.length≤paid ∧ paid≤Compute.blockLimit ∧ path.length%32=0 ∧
          path.length≤4096 ∧ control.headD 0=0xdb ∧ annex.all (fun (xs : Bytes) => xs.headD 0==0x50))) = some () := by
        unfold guard; rw [if_pos accept]; rfl
      rw [passed]
      simp only [bind,Option.bind_some]
      cases Candidate.spec item path script (FourHWire.decode ⟨item.toArray⟩ paid) with
      | none => rfl
      | some chosen =>
        simp only [Option.bind_some,CandidateHeader.result,bind]
        cases Compute.readHeader (chosen.program.map UInt8.toFin) with
        | none => rfl
        | some val => obtain ⟨hdr,rest⟩ := val; rfl
    · have deny : ¬(item.length≤paid ∧ paid≤Compute.blockLimit ∧ path.length%32=0 ∧ path.length≤4096 ∧
          control.headD 0=0xdb ∧ annex.all (fun (xs : Bytes) => xs.headD 0==0x50)) := fun h => fit ⟨h.1,h.2.1⟩
      rw [if_neg (show ¬(item.length≤paid ∧ paid≤Auth.DecodedFrame.maximum) from fit)]; simp only [guard,deny,if_false,failure,bind,Option.bind_none,Option.map_none]
  · rw [if_neg marked]
    have deny : ¬(item.length≤paid ∧ paid≤Compute.blockLimit ∧ path.length%32=0 ∧ path.length≤4096 ∧
          control.headD 0=0xdb ∧ annex.all (fun (xs : Bytes) => xs.headD 0==0x50)) := fun h => marked h.2.2
    change none = (do
      guard (item.length≤paid ∧ paid≤Compute.blockLimit ∧ path.length%32=0 ∧ path.length≤4096 ∧
        control.headD 0=0xdb ∧ annex.all (fun (xs : Bytes) => xs.headD 0==0x50))
      let c ← Candidate.spec item path script (FourHWire.decode ⟨item.toArray⟩ paid)
      let (hdr,_) ← Compute.readHeader (c.program.map UInt8.toFin)
      return (⟨c.program,stream,c.leafHash,annex,paid,hdr.declared⟩ : ReleaseHost.Envelope))
    simp only [guard,deny,if_false,failure,bind,Option.bind_none]

def authenticate (spent : Host.Output) (w : List Bytes) :=
  match w.reverse with
  | [control,item,stream] => frame spent.script stream item control none
  | [annex,control,item,stream] => frame spent.script stream item control (some annex)
  | _ => none

theorem authenticate_eq (spent : Host.Output) (w : List Bytes) :
    authenticate spent w = ReleaseHost.authenticateUsing Hash.sha256 FourHWire.decode spent w := by
  rw [←CompiledEnvelope.authenticate_eq]
  unfold authenticate CompiledEnvelope.authenticate
  generalize w.reverse = ws
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e,es⟩⟩⟩⟩⟩ <;> first | exact frame_eq .. | rfl

end RegScript.NanoBase.PresentedFrame
