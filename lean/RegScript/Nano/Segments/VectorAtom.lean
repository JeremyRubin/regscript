import RegScript.Nano.Hashing.PublishHash
import RegScript.Nano.Segments.GatherCount
import RegScript.Nano.Transaction.Route

set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe ControlBranch OperandFrame WalkHashOps TapeWalk TapeRefinement ReleaseMachine

private abbrev cs := RawSpend.cells

theorem vectorAtom (i : Input s extra) (regions : BorrowedRegions i) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (host : ReleaseMachine.Host) (auth : host.context.sha256=Hash.sha256) (h field : UInt8) (tail tags : Bytes)
    (pc len width ifs offset : Nat) (family : h.toNat/16=1) (shape : HashArgs field tail tags)
    (pos : Positioned (ports s extra) origin pc len os f) (tok : reader i pc len refs.length=.atom width (.ordinary h (field::tail))) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (PresentedExecution.workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc width refs ifs) f)
      (ReleaseMachine.ordinary host os offset h (field::tail) st) := by
  let w := hashArea s extra
  let p := PresentedExecution.ports s cs extra
  let dst := h.toNat%16
  have ⟨length,bytes⟩ := ordinaryPins i refs os f st old tok
  have head := bytes 0 (by simp)
  have number : TapeInvocation.readWord f ((ports s extra).bytes (pc+1))=field.toNat :=
    congrArg UInt8.toNat (bytes 1 (by simp))
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ f h (by simpa using head) (by omega),vectorSource host auth os offset h field tail tags st family shape]
  simp only [PresentedWalk.arms,family,Nat.reduceEqDiff,if_false,PresentedExecution.handlers,WalkHashOps.plan]
  change Option.Rel _ (eval (hashVector p w (by decide) (hashCharge s extra) dst pc width) f) _
  rw [WalkHashOps.hashVector]
  erw [TapeInvocation.selectWord _ 255 field.toNat _ f number (by have := field.toNat_lt; omega)]
  let size := field.toNat%32+1
  have fit : size≤32 := by unfold size; omega
  let next : WalkSegments.Next (M s extra) := fun used parts =>
    (hashCharge s extra (Compute.blocks used+VM.units parts) 1 (Compute.blocks used)).seq
      ((hash w size used prefixByte).seq (writeNode p w (by decide) dst))
  let finish_ := fun (qs : List Bytes) t => finishHash dst ((Hash.sha256 qs.flatten).take size)
    (Compute.blocks qs.flatten.length+VM.units qs.length) 1 (Compute.blocks qs.flatten.length) t
  have done_ : ∀ g qs (t : ReleaseMachine.State),t.code=[] → holds i refs os g t →
      Positioned (ports s extra) origin pc len os g → Prefix w g qs.flatten →
      HashRows w f g → qs.flatten.length≤1024 → qs.length≤64 →
      Option.Rel (holds i refs os) (eval (next qs.flatten.length qs.length) g) (finish_ qs t) := by
    intro g qs t empty live _ encoded _ room parts
    let data_ := qs.flatten
    let ticks := Compute.blocks data_.length+VM.units qs.length
    let digest := (Hash.sha256 data_).take size
    have narrow : digest.length=size := by simp [digest,Nat.min_eq_left fit]
    unfold next finish_
    apply publishHash i regions refs os g t live empty dst ticks 1 (Compute.blocks data_.length) (by dsimp [ticks,data_,Compute.blocks,VM.units];omega)
      digest (by omega)
    intro mid stable
    have retain := hashRetained s extra stable
    have front : Prefix w mid data_ := keepPrefix encoded (congrArg (fun v => WalkHashOps.buffer.get ((Product.left Data WalkSha.width).get v)) retain)
    obtain ⟨out,ran,result,fixed⟩ := hash_eq w size prefixByte data_ mid fit front
    refine ⟨out,?_,?_,?_⟩
    · rw [eval,ran,Option.bind_some];rfl
    · rw [valueOf,result,BankProgram.decode_encode 520 digest (by omega) (by omega)]
    · intro j off
      exact fixed j (by change ((hashArea s extra).localPin j).bind _=none;rw [off];rfl)
        (by change (((hashArea s extra).localPin j).bind _).bind _=none;rw [off];rfl)
  cases shape with
  | short tags high count =>
    have ext : pc+2+tail.length=pc+width := by simp only [List.length_cons] at length;omega
    have wire := (gatherBytes i refs os h [] field tail pc len width tok).tail
    have byte := field.toNat_lt
    simp only [count,if_neg (by omega : ¬tail.length=0),if_pos ext]
    exact gatherList i regions refs os origin pc len 1024 (by decide) next finish_ _ tail (pc+2) f
      {st with code:=tail} wire rfl (by omega) (framedCode i refs os f st old _) pos done_
  | long count tags low _ extent =>
    have ext : pc+width=(pc+2)+1+tags.length := by simp only [List.length_cons] at length;omega
    have wire := gatherBytes i refs os h [field] count tags pc len width tok
    let start := {st with code:=count::tags}
    have decoded := WalkSegments.limited_tail os.head? 1024 start count tags rfl
    rw [extent] at decoded
    simp only [Nat.div_eq_of_lt low,if_true,WalkHashOps.gather,ext]
    have result := gatherCount i regions refs os origin pc len 1024 (by decide) next finish_
      (holds i refs os) count tags (pc+2) f start wire rfl extent (framedCode i refs os f st old _) pos done_
    rw [decoded] at result
    exact result

end RegScript.NanoBase.MountedTrace
