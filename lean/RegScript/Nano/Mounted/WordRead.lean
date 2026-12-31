import RegScript.Nano.Values.WordPlan
import RegScript.Nano.Values.WordSource
import RegScript.Nano.Mounted.Literal

set_option maxRecDepth 8192
set_option maxHeartbeats 750000
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame TapeWalk ControlBranch PresentedExecution

private abbrev cs := RawSpend.cells

private theorem selectWord (p : WalkPayload.Ports n m bs cs') (stack : 0<bs) (next : UInt8 → Nat → Nat → Plan m)
    (h : UInt8) (pc w : Nat) (f : Frame m) (compact : Bool) (family : h.toNat/16=11)
    (op : octet f (fun j => p.source.pin (p.code (pc+1) j))=if compact then 43 else 42) :
    eval (WalkPayload.plan p stack next h pc w) f=
      eval (WalkPayload.readWord p stack ⟨h.toNat%16,Nat.mod_lt _ (by decide)⟩ compact w) f := by
  delta WalkPayload.plan;simp only [family]
  have pick (v : Fin 8 → Fin m) (k : Nat → Plan m) (b : UInt8) (value : octet f v=b) :
      eval (.word v 255 k) f=eval (k b.toNat) f := by
    change (if (octet f v).toNat≤255 then eval (k (octet f v).toNat) f else none)=_
    rw [value,if_pos (by have := b.toNat_lt;omega)]
  erw [pick _ _ _ op]
  cases compact <;> rfl

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.size StoreFrame.size RawSpend.cells MeteredCall.Size
  PresentedWalk.store PresentedWalk.scanned PresentedWalk.extension

/-- Read a four-byte word or canonical CompactSize from the retained
witness and publish its eight-byte little-endian value after the debit. -/
theorem readNumberAtom (i : Input s extra) (e : ReleaseHost.Envelope) (auth : PresentedFrame.observe s
    ((PresentedAdmission.authenticated s).get i.admission)=some e) (stream : e.stream=i.stream) (cap : i.stream.length<2^64)
    (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra)) (refs os) (f : Frame (M s extra))
    (st : ReleaseMachine.State) (old : holds i refs os f st) (host : ReleaseMachine.Host)
    (h : UInt8) (compact : Bool) (pc len w ifs offset : Nat) (family : h.toNat/16=11)
    (tok : reader i pc len refs.length=.atom w (.ordinary h [if compact then 43 else 42]))
    (borrow : PayloadSafe i) (safe : BorrowedSafe i) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra)
      (PresentedWalk.arms s 64 cs (workspace extra) (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h [if compact then 43 else 42] st) := by
  let p := PresentedExecution.ports s cs extra
  let dst : Fin 16 := ⟨h.toNat%16,Nat.mod_lt _ (by decide)⟩
  let kind := if compact then WalkPayload.Kind.compact else WalkPayload.Kind.read32
  obtain ⟨size,bytes⟩ := ordinaryPins i refs os f st old tok
  have head : octet f ((ports s extra).bytes pc)=h := bytes 0 (by simp)
  have op : octet f ((ports s extra).bytes (pc+1))=(if compact then 43 else 42) := bytes 1 (by simp)
  have byte : octet f ((ports s extra).bytes (pc+1))=kind.code := op.trans (by cases compact <;> rfl)
  have two : w=2 := size
  rw [WalkPayload.route s cs extra ops kind h defs call pc w refs ifs f family head byte]
  rw [selectWord p (by decide) ops.ordinary h pc w f compact family op,two,WalkPayload.numberSource compact host os offset h st family]
  let pos := streamAt s extra f
  have suffix : st.stream=i.stream.drop pos := old.1.stream
  have inside : pos≤p.length := by change pos≤s.stream;rw [←i.streamSize];exact old.1.atStream
  have length : st.stream.length=p.length-pos := by rw [suffix,List.length_drop,i.streamSize];rfl
  have wire := PolicyShape.offset_eq p.stream (p.source.get f) i.stream (witnessBytes i e auth stream refs os f st old) pos
  rw [←suffix] at wire
  rw [WalkPayload.readField p (by decide) dst f compact pos rfl inside st.stream length wire]
  unfold WalkPayload.numberResult
  cases parsed : WalkPayload.numberField compact st.stream with
  | none => exact .none
  | some field =>
    obtain ⟨enough,value,fee⟩ := WalkPayload.fieldView compact st.stream field parsed
    let base := {st with code:=[]}
    have clear : holds i refs os f base := framedCode i refs os f st old []
    simp only [Option.bind_some,bind,pure]
    apply payloadFee i refs os f base clear safe field.fee (by omega)
    intro g t held _
    let finish := pos+field.tagBytes+field.width
    have span : finish≤i.stream.length := by
      dsimp [finish];have len := congrArg List.length suffix;simp only [List.length_drop] at len;have live : pos≤i.stream.length := old.1.atStream;omega
    have moved := consumeTo i refs os g t held finish span (Nat.lt_of_le_of_lt span cap) (fun slot b => (borrow slot b).2.2)
    let updated := p.cursor.put g (fun j => finish.testBit j.val)
    have input := witnessBytes i e auth stream refs os updated _ moved
    let xs := (st.stream.drop field.tagBytes).take field.width
    have wide : xs.length=field.width := by simp [xs];omega
    have data : UlebSelect.Encoded (fun j => p.stream (pos+field.tagBytes+j)) (p.source.get updated) xs := by
      intro j live bit
      change _=(xs[j]).toBitVec.getLsbD bit.val
      simp only [xs,suffix,List.getElem_take,List.getElem_drop,Nat.add_assoc]
      exact input _ (by rw [wide] at live;dsimp [finish] at span;omega) bit
    have packed := WalkPayload.littleRow p.stream (p.source.get updated) (pos+field.tagBytes) xs data
    rw [wide,←value] at packed
    have done_ : i.stream.drop finish=st.stream.drop (field.tagBytes+field.width) := by rw [suffix,List.drop_drop];simp [finish,Nat.add_assoc]
    rw [done_] at moved
    have fit : (ReleaseWords.word field.value).length≤520 := by simp [ReleaseWords.word,VM.bigEndian]
    simpa only [Option.map_eq_bind,Function.comp_def,dst,p,finish,updated] using
      payloadWrite i refs os updated _ moved dst _ _ packed fit (fun slot b => ⟨(borrow slot b).1,(borrow slot b).2.1⟩)

end RegScript.NanoBase.MountedTrace
