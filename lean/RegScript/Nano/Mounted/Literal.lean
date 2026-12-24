import RegScript.Nano.Values.SpecialString
import RegScript.Nano.Segments.LiteralPlan
import RegScript.Nano.Payload.Read
import RegScript.Nano.Payload.Route
import RegScript.Nano.Mounted.Meter

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame TapeWalk ControlBranch PresentedExecution

private abbrev cs := RawSpend.cells
private abbrev payload (s : PresentedFrame.Shape) (extra : Nat) := PresentedExecution.ports s cs extra

def PayloadSafe (i : Input s extra) :=
  ∀ slot,i.borrowed=some slot → before slot (MountedSeed.store s extra) ∧ before slot (payload s extra).scratch ∧ before slot (ports s extra).streamPosition

private theorem bindResult {x : Option α} {y : Option β} (rel : Option.Rel r x y)
    (left : α → Option γ) (right : β → Option δ)
    (step : ∀ a b,y=some b → r a b → Option.Rel q (left a) (right b)) :
    Option.Rel q (x.bind left) (y.bind right) := by
  cases rel with
  | none => exact .none
  | some h => exact step _ _ rfl h

theorem payloadFee (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (safe : BorrowedSafe i) (fuel : Nat) (bound : fuel<2^32)
    (actual : Frame (M s extra) → Option (Frame (M s extra))) (expected : ReleaseMachine.State → Option ReleaseMachine.State)
    (next : ∀ g t,holds i refs os g t → t=WalkMeter.paid st fuel 0 → Option.Rel (holds i refs os) (actual g) (expected t)) :
    Option.Rel (holds i refs os) ((run ((payload s extra).fee fuel) f).bind actual)
      ((WalkMeter.chargeState st fuel 0).bind expected) := by
  have paid := charge i safe refs os f st old fuel 0 bound
  rw [←ControlBranch.correct] at paid
  apply bindResult paid actual expected
  intro g t balance held
  have value : t=WalkMeter.paid st fuel 0 := by unfold WalkMeter.chargeState at balance;split at balance <;> simp_all
  exact next g t held.1 value

private theorem literalCode (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (pc len w : Nat) (h : UInt8) (args : Bytes)
    (tok : reader i pc len refs.length=.atom w (.ordinary h args)) :
    UlebSelect.Encoded (fun j bit => (payload s extra).source.pin ((payload s extra).code (pc+1+j) bit)) f args := by
  obtain ⟨_,bytes⟩ := ordinaryPins i refs os f st old tok
  intro j inside bit
  have at_ : octet f ((ports s extra).bytes (pc+1+j))=args[j] := by
    have byte := bytes (j+1) (by simp;omega)
    rw [show pc+(j+1)=pc+1+j by omega] at byte
    exact byte
  exact (octet_at f _ bit).symm.trans (congrArg (fun b : UInt8 => b.toBitVec.getLsbD bit.val) at_)

private theorem sourceRow (pins : UlebSelect.BytePins n) (f : Frame n) (off used n_ : Nat) (args : Bytes)
    (wire : UlebSelect.Encoded (fun j => pins (off+j)) f args) (small : n_≤520) (room : used+n_≤args.length) :
    (fun j => (LiteralRow.pins pins (off+used) n_ j).read f) = BankProgram.encodeValue 520 ((args.drop used).take n_) := by
  rw [←LiteralRow.pins_eq (fun j => pins (off+j)) f args wire used n_ small room]
  funext j;simp only [LiteralRow.pins,Nat.add_assoc]

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.size StoreFrame.size RawSpend.cells MeteredCall.Size
  PresentedWalk.store PresentedWalk.scanned PresentedWalk.extension

theorem argumentAtom (i : Input s extra) (e : ReleaseHost.Envelope) (auth : PresentedFrame.observe s
    ((PresentedAdmission.authenticated s).get i.admission)=some e) (stream : e.stream=i.stream) (cap : i.stream.length<2^64)
    (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra)) (refs os) (f : Frame (M s extra))
    (st : ReleaseMachine.State) (old : holds i refs os f st) (host : ReleaseMachine.Host)
    (h : UInt8) (pc len w ifs offset : Nat) (family : h.toNat/16=11)
    (tok : reader i pc len refs.length=.atom w (.ordinary h [1]))
    (borrow : PayloadSafe i) (safe : BorrowedSafe i) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra)
      (PresentedWalk.arms s 64 cs (workspace extra) (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h [1] st) := by
  let p := payload s extra
  let dst : Fin 16 := ⟨h.toNat%16,Nat.mod_lt _ (by decide)⟩
  obtain ⟨size,bytes⟩ := ordinaryPins i refs os f st old tok
  have header : octet f ((ports s extra).bytes pc)=h := bytes 0 (by simp)
  have op : octet f ((ports s extra).bytes (pc+1))=1 := bytes 1 (by simp)
  rw [WalkPayload.route s cs extra ops .argument h defs call pc w refs ifs f family header op,
    WalkPayload.argumentSource host os offset h st family]
  simp only [WalkPayload.plan,family]
  erw [TapeInvocation.selectWord _ 255 1 _ f (congrArg UInt8.toNat op) (by decide)]
  have two : w=2 := size
  have new := framedCode i refs os f st old []
  let base := {st with code:=[]}
  have cleared : holds i refs os f base := new
  let pos := streamAt s extra f
  have suffix : st.stream=i.stream.drop pos := old.1.stream
  have inside : pos≤p.length := by change pos≤s.stream;rw [←i.streamSize];exact old.1.atStream
  have length : st.stream.length=p.length-pos := by rw [suffix,List.length_drop,i.streamSize];rfl
  have wire := PolicyShape.offset_eq p.stream (p.source.get f) i.stream (witnessBytes i e auth stream refs os f st old) pos
  rw [←suffix] at wire
  erw [two,WalkPayload.argumentAt p (by decide) dst f pos rfl inside st.stream length wire]
  unfold WalkPayload.literal
  cases parsed : VM.readCompact st.stream with
  | none => exact .none
  | some pair =>
    obtain ⟨n,r⟩ := pair
    have info := WalkPayload.compactBounds st.stream r n parsed
    simp only [Option.bind_some,Bool.false_eq_true,if_false,guard,bind,pure]
    by_cases fits : n≤520 ∧ n≤r.length
    · rw [if_pos fits,if_pos fits,Option.bind_some]
      apply payloadFee i refs os f base cleared safe (VM.units n) (by unfold VM.units;omega)
      intro g t held _
      let used := st.stream.length-r.length
      let finish := pos+used+n
      have span : pos+used+n≤i.stream.length := by
        dsimp [used];have len := congrArg List.length suffix;simp only [List.length_drop] at len;have off := old.1.atStream;omega
      have moved := consumeTo i refs os g t held finish span (Nat.lt_of_le_of_lt span cap) (fun slot b => (borrow slot b).2.2)
      let updated := p.cursor.put g (fun j => finish.testBit j.val)
      have input := witnessBytes i e auth stream refs os updated _ moved
      have encoded := LiteralRow.pins_eq p.stream (p.source.get updated) i.stream input (pos+used) n fits.1 span
      have after : i.stream.drop (pos+used)=r := by rw [←List.drop_drop,←suffix];exact info.2.2
      have done_ : i.stream.drop finish=r.drop n := by change i.stream.drop (pos+used+n)=_;rw [←List.drop_drop,after]
      rw [after] at encoded
      rw [done_] at moved
      simpa only [Option.map_eq_bind,Function.comp_def,dst,p,used] using payloadWrite i refs os updated _ moved dst _ (r.take n) encoded (by simp;omega) (fun slot b => ⟨(borrow slot b).1,(borrow slot b).2.1⟩)
    · rw [if_neg fits,if_neg fits];exact .none

theorem constantAtom (i : Input s extra)
    (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra)) (refs os) (f : Frame (M s extra))
    (st : ReleaseMachine.State) (old : holds i refs os f st) (host : ReleaseMachine.Host)
    (h b : UInt8) (rest : Bytes) (pc len w ifs offset : Nat) (family : h.toNat/16=2)
    (tok : reader i pc len refs.length=.atom w (.ordinary h (b::rest)))
    (plain : b ≠ 255) (borrow : PayloadSafe i) (safe : BorrowedSafe i) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra)
      (PresentedWalk.arms s 64 cs (workspace extra) (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h (b::rest) st) := by
  let p := payload s extra
  let dst : Fin 16 := ⟨h.toNat%16,Nat.mod_lt _ (by decide)⟩
  let args := b::rest
  obtain ⟨size,bytes⟩ := ordinaryPins i refs os f st old tok
  have header : octet f ((ports s extra).bytes pc)=h := bytes 0 (by simp)
  have first : octet f ((ports s extra).bytes (pc+1))=b := bytes 1 (by simp)
  have width : w=1+args.length := size
  have live : ¬w<2 := by simp only [List.length_cons] at size;omega
  have code : b.toNat≠255 := fun eq => plain (UInt8.toNat_inj.mp eq)
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ _ _ header (by omega),
    WalkPayload.constantSource host os offset h args st family (by simp [args,plain])]
  simp only [PresentedWalk.arms,PresentedExecution.handlers,WalkHashOps.plan,WalkFields.plan,
    WalkPayload.plan,family,if_neg (by decide : ¬2=12),if_neg (by decide : ¬2=10),WalkPayload.constantPlan,if_neg live]
  erw [TapeInvocation.selectWord _ 255 b.toNat _ f (congrArg UInt8.toNat first) (by have := b.toNat_lt;omega)]
  rw [if_neg code]
  have new := framedCode i refs os f st old []
  let base := {st with code:=[]}
  have cleared : holds i refs os f base := new
  rw [width,WalkPayload.inlineAt p (by decide) dst pc f args (literalCode i refs os f st old pc len w h args tok)]
  unfold WalkPayload.literal
  cases parsed : VM.readCompact args with
  | none => exact .none
  | some pair =>
    obtain ⟨n,r⟩ := pair
    have info := WalkPayload.compactBounds args r n parsed
    simp only [Option.bind_some,if_true,guard,bind,pure]
    by_cases fits : n≤520 ∧ n=r.length
    · rw [if_pos fits,if_pos fits,Option.bind_some]
      apply payloadFee i refs os f base cleared safe (VM.units n) (by unfold VM.units;omega)
      intro g t held _
      let used := args.length-r.length
      have wire := literalCode i refs os g t held pc len w h args tok
      have encoded := sourceRow p.code (p.source.get g) (pc+1) used n args wire fits.1 (by dsimp [used];omega)
      rw [info.2.2] at encoded
      simpa only [Option.map_eq_bind,Function.comp_def,dst,p,used] using payloadWrite i refs os g t held dst _ (r.take n) encoded (by simp;omega) (fun slot b => ⟨(borrow slot b).1,(borrow slot b).2.1⟩)
    · rw [if_neg fits,if_neg fits];exact .none

theorem specialAtom (i : Input s extra)
    (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra)) (refs os) (f : Frame (M s extra))
    (st : ReleaseMachine.State) (old : holds i refs os f st) (host : ReleaseMachine.Host)
    (h id : UInt8) (pc len w ifs offset : Nat) (family : h.toNat/16=2)
    (tok : reader i pc len refs.length=.atom w (.ordinary h [255,id]))
    (valid : id.toNat≤ReleaseConstantFields.lastID) (borrow : PayloadSafe i) (safe : BorrowedSafe i) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra)
      (PresentedWalk.arms s 64 cs (workspace extra) (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h [255,id] st) := by
  let dst : Fin 16 := ⟨h.toNat%16,Nat.mod_lt _ (by decide)⟩
  obtain ⟨v,value,length⟩ := WalkPayload.specialValue id valid
  obtain ⟨size,bytes⟩ := ordinaryPins i refs os f st old tok
  have header : octet f ((ports s extra).bytes pc)=h := bytes 0 (by simp)
  have escape : octet f ((ports s extra).bytes (pc+1))=255 := bytes 1 (by simp)
  have tag : octet f ((ports s extra).bytes (pc+2))=id := bytes 2 (by simp)
  rw [show w=3 from size,TapeBytes.ordinary _ _ _ _ _ _ _ _ _ _ header (by omega),
    WalkPayload.specialSource host os offset h id st family valid v value]
  simp only [PresentedWalk.arms,PresentedExecution.handlers,WalkHashOps.plan,WalkFields.plan,
    WalkPayload.plan,family,if_neg (by decide : ¬2=12),if_neg (by decide : ¬2=10),WalkPayload.constantPlan,
    if_neg (by decide : ¬3<2)]
  erw [TapeInvocation.selectWord _ 255 255 _ f (congrArg UInt8.toNat escape) (by decide)]
  simp only [if_true]
  erw [TapeInvocation.selectWord _ ReleaseConstantFields.lastID id.toNat _ f (congrArg UInt8.toNat tag) valid]
  simp only [value,eval]
  apply payloadFee i refs os f {st with code:=[]} (framedCode i refs os f st old []) safe 4 (by decide)
  intro g t held _
  exact payloadWrite i refs os g t held dst (OperandFrame.constant v) v rfl (by omega)
    (fun slot b => ⟨(borrow slot b).1,(borrow slot b).2.1⟩)

end RegScript.NanoBase.MountedTrace
