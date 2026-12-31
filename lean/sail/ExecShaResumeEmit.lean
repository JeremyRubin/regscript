import ExecShaResumeOutput

/-! Publish the digest or the first 32 bytes of a saved state. Both variants leave the caller's remaining output capacity untouched. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}
  {base : RAM} {n table ret : Nat}
  {out : Option Bytes}

structure Destination (domain : Nat → Prop) (v : Registers) : Prop where
  mapped : Mapped domain 103 (v 16)
  room : v 16+103 < 2^64
  above : v 2 ≤ v 16

def Returns (v : Registers) (sp n : Nat) (a base : RAM) :=
  ∀ i, (i < sp-432 ∨ sp+288 ≤ i) → (i < v 16 ∨ v 16+n ≤ i) → a i = base i

structure Published (domain : Nat → Prop) (v w : Registers) (pc sp : Nat) (base m : RAM)
    (st : Extensions.StreamingSha.State) (final : Bool) : Prop extends Frame domain v w pc sp m where
  state : Update.Context domain m (sp+72) st
  pending : w 19 = sp+104
  dest : w (destReg final) = v 16
  bytes : SourceOp.Borrow domain m (v 16) (Sha256Frame.digestBytes st.words)
  writes : Returns v sp 32 m base

theorem Code.beginEmit (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if finish then start+235 else start+268) w m)
    (live : Live domain v w pc sp base m st) (pending : w 19 = sp+104)
    (src : finish = true → w 8 = sp+72) :
    ∃ f t, Frame domain v t pc sp m ∧ Writing v t sp finish 0 ∧
      Link.AtPC text domain s f (outputPC start finish) t m := by
  cases finish
  · let t := saveRegs rv w (v 16)
    have frame : Frame domain v t pc sp m := by
      unfold t saveRegs
      iterate 5 refine Frame.put ?_ _ _ (by decide)
      exact live.toFrame
    have ctx : rv.plus (w 2) 72 = sp+72 := by rw [live.ptr,live.stack.addr (by decide)]
    refine ⟨fuel+5,t,frame,⟨ctx,rfl,rfl,rfl,rfl,pending⟩,?_⟩
    simp only [Bool.false_eq_true,↓reduceIte] at hit
    apply hit.then_segment image (by decide)
    rw [code.save,live.ptr,live.stack.addr (by decide)]
    exact Link.Reaches.load (fun j lo hi => live.stack.here j (by omega) (by omega))
      live.params.out (.tail _ _ _ _)
  let t := digestRegs rv w (v 16)
  have frame : Frame domain v t pc sp m := by
    unfold t digestRegs
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact live.toFrame
  refine ⟨fuel+4,t,frame,⟨src rfl,rfl,rfl,rfl,rfl,pending⟩,?_⟩
  rw [if_pos rfl] at hit
  apply hit.then_segment image (by decide)
  rw [code.digest,live.ptr,live.stack.addr (by decide)]
  exact Link.Reaches.load (fun j lo hi => live.stack.here j (by omega) (by omega))
    live.params.out (.tail _ _ _ _)

theorem Code.publish (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if finish then start+235 else start+268) w m)
    (live : Live domain v w pc sp base m st) (pending : w 19 = sp+104)
    (src : finish = true → w 8 = sp+72) (dst : Destination domain v) :
    ∃ f t a, Published domain v t pc sp base a st finish ∧
      Link.AtPC text domain s f (outputPC start finish+11) t a := by
  obtain ⟨_,r,frame,regs,entry⟩ := code.beginEmit image hit live pending src
  obtain ⟨f,t,after,result,next⟩ := code.emitOctets (st := st) (m := m) (i := 0)
    image entry frame regs live.state.words (by decide) dst.above dst.room
  have := live.stack.top
  have := dst.above
  have := dst.room
  let a := written m v st 32
  have payload : SourceOp.Borrow domain a (v 16) (Sha256Frame.digestBytes st.words) := by
    unfold a written
    rw [← digestLength st.words]
    exact writeOctets.borrow (by rw [digestLength]; omega) (fun j lo hi =>
      dst.mapped j lo (by rw [digestLength] at hi; omega))
  exact ⟨f,t,a,⟨after,live.state.keep (fun j lo hi => writeOctets.keep (by omega)),
    result.pending,result.dest,payload,fun j free away =>
      (writeOctets.keep away).trans (live.writes j free)⟩,next⟩

theorem Code.emitDigest (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+235) w m)
    (live : Live domain v w pc sp base m st) (pending : w 19 = sp+104)
    (src : w 8 = sp+72) (dst : Destination domain v) :
    Answer text domain s v pc base (some (Sha256Frame.digestBytes st.words)) := by
  obtain ⟨n,t,a,done,next⟩ := code.publish (finish := true) image hit live pending (fun _ => src) dst
  have after : Link.AtPC text domain s (n+2) (start+253) (doneRegs rv t) a :=
    next.then_tail image (by decide) (code.done rv t)
  refine code.leave image after (done.toFrame.put 10 (rv.plus 0 32) (by decide)) ?_
    ?_ done.bytes ?_
  · exact (digestLength _).symm
  · change (Sha256Frame.digestBytes st.words).length ≤ 103
    rw [digestLength]
    decide
  · change Returns v sp (Sha256Frame.digestBytes st.words).length a base
    rw [digestLength]
    exact done.writes

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
