import ExecShaResumeBits

/-! Combine both update calls of FINALIZE into a single semantic extension by the SHA-256 suffix. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}
  {base : RAM} {n table ret : Nat}
  {out : Option Bytes}

private theorem digestExt (st : Extensions.StreamingSha.State) :
    Extensions.StreamingSha.digest st =
      Sha256Frame.digestBytes (Extensions.StreamingSha.extend st (Sha256Frame.suffix st.count)).words :=
  rfl

theorem Code.final (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (sha : Update.Code (loadLinked text 0) update)
    (hit : Link.AtPC text domain s fuel (start+203) w m)
    (live : Live domain v w pc sp base m st) (pending : w 19 = sp+104)
    (ok : valid st) (ro : Constants domain base) (dst : Destination domain v) :
    Answer text domain s v pc base (some (Extensions.StreamingSha.digest st)) := by
  refine code.pad image sha hit live pending ok ro ?_
  intro back f r a next after src count shifted head
  let u := bitsRegs rv r
  let t := put u 1 (address (start+235))
  let z := bitRAM a sp st.count
  have prep : Link.AtPC text domain back (f+18) (start+233) u z := by
    apply next.then_segment image (by decide)
    rw [code.bits,after.ptr,count,shifted]
    simp (disch := decide) only [after.stack.addr]
    iterate 8 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  have call : Link.AtPC text domain back (f+18+2) update t z :=
    prep.then_tail image (by decide) (Replay.direct_call code.lengthUpdate _)
  have kept : Live domain v t pc sp base z (Resume.push st (Resume.pad st.count)) := by
    unfold t u bitsRegs
    iterate 11 refine Live.put ?_ _ _ (by decide)
    exact after.scratch (fun _ => bitRAM.keep)
  have ctx : rv.plus (r 2) 72 = sp+72 := by rw [after.ptr,after.stack.addr (by decide)]
  have input : rv.plus (r 2) 176 = sp+176 := by rw [after.ptr,after.stack.addr (by decide)]
  have len : rv.plus 0 8 = (Resume.bits st.count).length := (bits.size _).symm
  have := ok.1
  have := pad.bound st.count
  refine kept.invoke sha image call ro (ret := start+235) rfl ctx input len
    (bitRAM.source live.stack) (fun _ => .inr (.inr (by omega)))
    (by rw [bits.size,push_count]; omega) ?_
  intro done g q b last active regs
  unfold Resume.push at active
  rw [Extensions.StreamingSha.extend_append,suffix] at active
  rw [digestExt]
  exact code.emitDigest image last active ((regs 19 rfl).trans head)
    ((regs 8 rfl).trans src) dst

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
