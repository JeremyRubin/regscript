import ExecShaResumeEmit

/-! A saved continuation concatenates the big-endian chaining words, little-endian byte count and the pending suffix. Only the suffix is copied out of the context. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}
  {base : RAM} {n table ret : Nat}
  {out : Option Bytes}

private theorem append (left : SourceOp.Borrow domain m p xs)
    (right : SourceOp.Borrow domain m (p+xs.length) ys) :
    SourceOp.Borrow domain m p (xs++ys) := by
  have := right.room
  refine ⟨by rw [List.length_append]; omega,?_,?_⟩
  · rw [List.length_append]
    intro j lo hi
    by_cases front : j < p+xs.length
    · exact left.mapped j lo front
    exact right.mapped j (by omega) (by omega)
  intro j x get
  by_cases first : j < xs.length
  · rw [List.getElem?_append_left first] at get
    exact left.bytes _ _ get
  rw [List.getElem?_append_right (by omega)] at get
  rw [show p+j = p+xs.length+(j-xs.length) by omega]
  exact right.bytes _ _ get

def withCount (m : RAM) (v : Registers) (st : Extensions.StreamingSha.State) :=
  PolicyOp.WriteWord.storeBytes m (v 16+32) st.count 8

def headerBytes (st : Extensions.StreamingSha.State) :=
  Sha256Frame.digestBytes st.words ++ Host.le 8 st.count

theorem headerBytes.length (st : Extensions.StreamingSha.State) : (headerBytes st).length = 40 := by
  simp [headerBytes,digestLength,Host.le]

theorem Code.send (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+284) w m)
    (live : Published domain v w pc sp base m st false) (dst : Destination domain v) :
    ∃ t, Frame domain v t pc sp (withCount m v st) ∧
      t 10 = v 16+40 ∧ t 11 = sp+104 ∧ t 12 = st.pending.length ∧
      Link.CopyCall domain t (start+305) ∧
      Link.AtPC text domain s (fuel+19+2) 49152 t (withCount m v st) := by
  have := live.stack.top
  have := live.stack.fits
  have := dst.above
  have := dst.room
  have := live.state.used
  have out : w 10 = v 16 := live.dest
  let r := storeCountRegs rv w st.count
  let t := put r 1 (address (start+305))
  have active : Frame domain v t pc sp (withCount m v st) := by
    unfold t r storeCountRegs
    iterate 12 refine Frame.put ?_ _ _ (by decide)
    exact live.toFrame.keep (fun j lo hi => PolicyOp.WriteWord.storeBytes.keep (by omega))
  have prep : Link.AtPC text domain s (fuel+19) (start+303) r (withCount m v st) := by
    apply hit.then_segment image (by decide)
    rw [code.storeCount,live.ptr,live.stack.addr (by decide),out]
    have off {j : Nat} (small : j < 40) : rv.plus (v 16) j = v 16+j := Nat.mod_eq_of_lt (by omega)
    simp (disch := decide) only [off]
    refine Link.Reaches.load (fun j lo hi => live.stack.here j (by omega) (by omega))
      live.state.count ?_
    iterate 8 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  have call : Link.AtPC text domain s (fuel+19+2) 49152 t (withCount m v st) :=
    prep.then_tail image (by decide) (Replay.direct_call code.writePending _)
  have dest : t 10 = v 16+40 := by
    change rv.plus (w 10) 40 = _
    rw [out]
    exact Nat.mod_eq_of_lt (by omega)
  have src : t 11 = sp+104 := by
    change rv.plus (w 19) 0 = _
    rw [live.pending]
    exact Nat.mod_eq_of_lt (by omega)
  have len : t 12 = st.pending.length :=
    (Nat.and_two_pow_sub_one_eq_mod st.count 6).trans live.state.used.symm
  exact ⟨t,active,dest,src,len,
    ⟨⟨rfl,by omega,fun j lo hi => dst.mapped j (by omega) (by omega),by omega,
      fun j lo hi => live.stack.here j (by omega) (by omega)⟩,by omega⟩,call⟩

theorem Code.emitState (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+268) w m)
    (live : Live domain v w pc sp base m st) (pending : w 19 = sp+104)
    (ok : valid st) (dst : Destination domain v) :
    Answer text domain s v pc base (some (encode st)) := by
  obtain ⟨_,r,a,after,next⟩ := code.publish (finish := false) image hit live pending
    (fun h => by contradiction) dst
  obtain ⟨t,frame,dest,src,len,abi,call⟩ := code.send image next after dst
  have := dst.above
  have := dst.room
  have := live.stack.top
  have := ok.2
  let b := withCount a v st
  have same (j : Nat) (away : j < v 16+32 ∨ v 16+40 ≤ j) : b j = a j :=
    PolicyOp.WriteWord.storeBytes.keep (by omega)
  have count : SourceOp.Borrow domain b (v 16+32) (Host.le 8 st.count) := by
    rw [show Host.le 8 st.count = ReleaseWords.word st.count from rfl]
    exact PolicyOp.WriteWord.storeBytes.value (by omega)
      (fun j lo hi => dst.mapped j (by omega) (by omega))
  have head : SourceOp.Borrow domain b (v 16) (headerBytes st) := by
    apply append (after.bytes.keep (fun i lo hi => same i (by rw [digestLength] at hi; omega)))
    rw [digestLength]
    exact count
  have bytes := after.state.pending.keep (a := b) (fun j lo hi => same j (by omega))
  refine .copy call abi ?_
  intro back u ready cover regs
  rw [dest,src,len] at cover
  let z := Link.moveBytes b (v 16+40) (sp+104) st.pending.length
  have keep (j : Nat) (away : j < v 16+40 ∨ v 16+40+st.pending.length ≤ j) :
      z j = b j := if_neg (by omega)
  have suffix : SourceOp.Borrow domain z (v 16+40) st.pending := by
    refine ⟨by omega, fun j lo hi => dst.mapped j (by omega) (by omega),?_⟩
    intro i x found
    have inside := (List.getElem?_eq_some_iff.mp found).choose
    rw [readLE,show z (v 16+40 + i) = b (sp+104 + i) from Link.moveBytes.read i inside]
    exact bytes.bytes _ _ found
  have encoded : SourceOp.Borrow domain z (v 16) (encode st) := by
    apply append (head.keep (fun j lo hi => keep j (by rw [headerBytes.length] at hi; omega)))
    rw [headerBytes.length]
    exact suffix
  have restored := frame.resume (a := z) regs (fun j lo hi => keep j (by omega))
  have field : readLE z 8 (sp+168) = st.count :=
    (read_same _ _ (fun j lo hi => (keep j (by omega)).trans
      (same j (by omega)))).trans after.state.count
  let q := resultRegs rv u st.count
  have last : Link.AtPC text domain back 4 (start+253) q z := by
    apply image.segment (by decide) ready cover
    rw [code.result,restored.ptr,restored.stack.addr (by decide)]
    exact Link.Reaches.load (fun j lo hi => live.stack.here j (by omega) (by omega))
      field (.tail _ _ _ _)
  have validFrame : Frame domain v q pc sp z := by
    unfold q resultRegs
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact restored
  obtain ⟨size,capacity⟩ := encoded_size st ok
  refine code.leave image last validFrame ?_ capacity encoded ?_
  · change rv.plus (rv.mask st.count 63) 40 = (encode st).length
    rw [size, show rv.mask st.count 63 = st.count%64 from Nat.and_two_pow_sub_one_eq_mod _ 6]
    exact (Nat.mod_eq_of_lt (by omega)).trans (Nat.add_comm _ _)
  change Returns v sp (encode st).length z base
  exact fun j free away => (keep j (by omega)).trans
    ((same j (by omega)).trans (after.writes j free (by omega)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
