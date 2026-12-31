import ExecShaResumePending

/-! The three malformed-state exits return zero with the output untouched. Every valid state initializes the same byte count, pending suffix and chaining words as the public decoder. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}

theorem Code.load (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m)
    (args : Args domain v pc m saved parts finish framed)
    (resume : ∀ back t a sp, Ready back t (ptr (start+157)) → Covers back a domain →
      Frame domain v t pc sp a → Params v sp a → Writes sp a m → t 9 = v 13 →
      t 19 = sp+104 → Update.Context domain a (sp+72) (unpack saved) →
      valid (unpack saved) → Extensions.StreamingSha.decode saved = some (unpack saved) →
      Answer text domain back v pc m (Sha.result saved parts finish framed)) :
    Answer text domain s v pc m (Sha.result saved parts finish framed) := by
  let sp := v 2 - 288
  have top : v 2 = sp+288 := by have := args.room; unfold sp; omega
  have reject (invalid : Extensions.StreamingSha.decode saved = none) :
      Sha.result saved parts finish framed = none := by simp [Sha.result,invalid]
  obtain ⟨t,frame,count,src,len,table,final,framing,out,next⟩ := code.enter image hit args top
  by_cases short : saved.length < 40
  · rw [if_pos short] at next
    rw [reject (decode_short short)]
    exact code.fail image next frame (fun j free => savedRAM.keep (by omega)) (args.fits 16)
  rw [if_neg short] at next
  have enough : 40 ≤ saved.length := by omega
  refine code.clearState image next frame args.fits count src len table final framing out ?_
  intro back u b ready cover active params writes total ptr
  have header : Header domain v sp b saved := by
    have safe := args.safe
    unfold Outside at safe
    rw [active.stack.baseAddr,top] at safe
    exact ⟨enough,writes.keep active.stack args.safe args.state,by omega⟩
  obtain ⟨read,done⟩ := code.header image ready cover ⟨active,total,ptr⟩ header
  obtain ⟨r,validated,low,checked⟩ := code.recover image done read
    (assembled.decoded u saved enough)
  let a := decodedRAM sp (spills sp b saved) saved
  have same (j : Nat) (away : j < sp+48 ∨ sp+176 ≤ j) : a j = b j :=
    (decodedRAM.keep _ _ _ (by omega)).trans (spills.keep _ _ _ (by omega))
  have keep : Writes sp a m := fun j h => (same j (by omega)).trans (writes j h)
  have fields := params.keep (a := a) (fun j lo hi => same j (by omega))
  have decoded := decode_long enough
  by_cases high : (unpack saved).count / 2^61 ≠ 0
  · rw [if_pos high] at checked decoded
    rw [reject decoded]
    exact code.fail image checked validated.toFrame keep (args.fits 16)
  rw [if_neg high] at checked decoded
  obtain ⟨q,last,size,tailPC⟩ := code.validateSize image checked validated fields args.size enough low
  by_cases bad : saved.length ≠ (unpack saved).count % 64 + 40
  · rw [if_pos bad] at tailPC decoded
    rw [reject decoded]
    exact code.fail image tailPC last.toFrame keep (args.fits 16)
  rw [if_neg bad] at tailPC decoded
  have ok : valid (unpack saved) :=
    ⟨by omega,by have : (unpack saved).pending.length = saved.length-40 := List.length_drop; omega⟩
  have borrowed : Header domain v sp a saved :=
    ⟨enough,keep.keep active.stack args.safe args.state,header.away⟩
  refine code.loadPending image tailPC last fields borrowed (decodedRAM.state _ _ _)
    (decodedRAM.count _ _ _ enough) ok size ?_
  intro after q z ready' cover' frame' fields' change count' buf state
  exact resume after q z sp ready' cover' frame' fields' (change.trans keep) count' buf state ok decoded

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
