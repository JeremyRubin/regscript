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
    (host : ReleaseMachine.Host) (auth : host.context.sha256=Hash.sha256) (h size count : UInt8) (tags : Bytes)
    (pc len width ifs offset : Nat) (family : h.toNat/16=1) (size_ : count.toNat=tags.length)
    (pos : Positioned (ports s extra) origin pc len os f) (tok : reader i pc len refs.length=.atom width (.ordinary h (size::count::tags))) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (PresentedExecution.workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc width refs ifs) f)
      (ReleaseMachine.ordinary host os offset h (size::count::tags) st) := by
  let w := hashArea s extra
  let p := PresentedExecution.ports s cs extra
  let dst := h.toNat%16
  have ⟨length,bytes⟩ := ordinaryPins i refs os f st old tok
  have head := bytes 0 (by simp)
  have number : TapeInvocation.readWord f ((ports s extra).bytes (pc+1))=size.toNat :=
    congrArg UInt8.toNat (bytes 1 (by simp))
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ f h (by simpa using head) (by omega),vectorSource host auth os offset h size count tags st family]
  simp only [PresentedWalk.arms,family,Nat.reduceEqDiff,if_false,PresentedExecution.handlers,WalkHashOps.plan]
  change Option.Rel _ (eval (hashVector p w (by decide) (hashCharge s extra) dst pc width) f) _
  rw [WalkHashOps.hashVector]
  by_cases fit : size.toNat≤32
  · erw [TapeInvocation.selectWord _ 32 size.toNat _ f number fit]
    by_cases zero : size.toNat=0
    · simp only [if_pos zero,if_neg (show ¬(1≤size.toNat ∧ size.toNat≤32) by omega)];exact .none
    rw [if_neg zero,if_pos (show 1≤size.toNat ∧ size.toNat≤32 by omega)]
    have ext : pc+width=(pc+2)+1+tags.length := by simp only [List.length_cons] at length;omega
    have wire := gatherBytes i refs os h [size] count tags pc len width tok
    let begin_ := {st with code:=count::tags}
    simp only [WalkHashOps.gather,ext]
    apply gatherCount i regions refs os origin pc len 1024 (by decide) _
      (fun qs t => finishHash dst ((Hash.sha256 qs.flatten).take size.toNat) (Compute.blocks qs.flatten.length+VM.units qs.length) 1 (Compute.blocks qs.flatten.length) t) _ count tags (pc+2) f begin_ (by simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.add_assoc] using wire)
      rfl size_ (framedCode i refs os f st old _) pos
    intro g qs t empty live _ encoded _ room parts
    let data_ := qs.flatten
    let ticks := Compute.blocks data_.length+VM.units qs.length
    let digest := (Hash.sha256 data_).take size.toNat
    have narrow : digest.length=size.toNat := by simp [digest,Nat.min_eq_left fit]
    apply publishHash i regions refs os g t live empty dst ticks 1 (Compute.blocks data_.length) (by dsimp [ticks,data_,Compute.blocks,VM.units];omega)
      digest (by omega)
    intro mid stable
    have retain := hashRetained s extra stable
    have front : Prefix w mid data_ := keepPrefix encoded (congrArg (fun v => WalkHashOps.buffer.get ((Product.left Data WalkSha.width).get v)) retain)
    obtain ⟨out,ran,result,fixed⟩ := hash_eq w size.toNat prefixByte data_ mid fit front
    refine ⟨out,?_,?_,?_⟩
    · rw [eval,ran,Option.bind_some];rfl
    · rw [valueOf,result,BankProgram.decode_encode 520 digest (by omega) (by omega)]
    · intro j off
      exact fixed j (by change ((hashArea s extra).localPin j).bind _=none;rw [off];rfl)
        (by change (((hashArea s extra).localPin j).bind _).bind _=none;rw [off];rfl)
  · change Option.Rel _ (if TapeInvocation.readWord f ((ports s extra).bytes (pc+1))≤32 then _ else none) _
    rw [number,if_neg fit,if_neg (show ¬(1≤size.toNat ∧ size.toNat≤32) by omega)];exact .none

end RegScript.NanoBase.MountedTrace
