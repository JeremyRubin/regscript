import ExecShaResumeState

/-! Restore only the pending suffix. The state may alias the caller's output because this memcpy occurs before any output byte is written. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}

theorem Code.loadPending (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+151) w m)
    (live : Reading domain v w pc sp m) (params : Params v sp m) (src : Header domain v sp m xs)
    (state : Update.Stored m (sp+72) (unpack xs).words)
    (count : readLE m 8 (sp+168) = (unpack xs).count)
    (ok : valid (unpack xs)) (len : w 10 = xs.length)
    {post : Cpu → Prop}
    (resume : ∀ back t a, Ready back t (ptr (start+157)) → Covers back a domain →
      Frame domain v t pc sp a → Params v sp a → Writes sp a m → t 9 = v 13 →
      t 19 = sp+104 → Update.Context domain a (sp+72) (unpack xs) →
      Link.ThroughMemory text domain post back) : Link.ThroughMemory text domain post s := by
  have := live.stack.top
  have := live.stack.fits
  have := src.size
  have := src.source.room
  have := src.away
  have := ok.2
  have length : (unpack xs).pending.length = xs.length-40 := List.length_drop
  let r := pendingRegs rv w
  let u := put r 1 (address (start+157))
  have active : Frame domain v u pc sp m := by
    unfold u r pendingRegs
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact live.toFrame
  have call : Link.AtPC text domain s (fuel+4+2) 49152 u m :=
    (hit.then_tail image (by decide) (code.pending rv w)).then_tail image (by decide)
      (Replay.direct_call code.copyPending _)
  have buffer : u 19 = sp+104 := by
    change rv.plus (w 2) 104 = _
    rw [live.ptr,live.stack.addr (by decide)]
  have dst : u 10 = sp+104 := by
    change rv.plus (u 19) 0 = _
    rw [buffer]
    exact Nat.mod_eq_of_lt (by omega)
  have fields (op : Alu) (r : Registers) :
      let t := put (pendingRegs op r) 1 (address (start+157))
      t 11 = op.plus (r 18) 40 ∧ t 12 = op.plus (r 10) (2^64-40) ∧ t 9 = r 9 :=
    ⟨rfl,rfl,rfl⟩
  obtain ⟨arg1,arg2,saved⟩ := fields rv w
  have input : u 11 = v 10+40 := by
    refine arg1.trans ?_
    rw [live.source]
    exact Nat.mod_eq_of_lt (by omega)
  have qty : u 12 = (unpack xs).pending.length := by
    refine arg2.trans ?_
    rw [len,length]
    change (xs.length + (2^64-40)) % 2^64 = _
    rw [show xs.length+(2^64-40) = xs.length-40+2^64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have abi : Link.CopyCall domain u (start+157) :=
    ⟨⟨rfl,by omega,fun j lo hi => live.stack.here j (by omega) (by omega),by omega,
      fun j lo hi => src.source.mapped j (by omega) (by omega)⟩,by omega⟩
  refine .copy call abi ?_
  intro back t ready cover regs
  rw [dst,input,qty] at cover
  let a := Link.moveBytes m (sp+104) (v 10+40) (unpack xs).pending.length
  have same (i : Nat) (away : i < sp+104 ∨ sp+168 ≤ i) : a i = m i := if_neg (by omega)
  have bytes : SourceOp.Borrow domain m (v 10+40) (unpack xs).pending := src.source.drop src.size
  have stored : SourceOp.Borrow domain a (sp+104) (unpack xs).pending := by
    refine ⟨by omega,fun j lo hi => live.stack.here j (by omega) (by omega),?_⟩
    intro j b found
    have inside := (List.getElem?_eq_some_iff.mp found).choose
    rw [readLE,show a (sp+104+j) = m (v 10+40+j) from Link.moveBytes.read j inside]
    exact bytes.bytes j b found
  exact resume back t a ready cover
    (active.resume regs (fun j lo hi => same j (by omega)))
    (params.keep (fun j lo hi => same j (by omega)))
    (fun j away => same j (by omega)) ((regs 9 (by decide) rfl).trans (saved.trans live.count))
    ((regs 19 (by decide) rfl).trans buffer)
    ⟨state.keep (fun j lo hi => same j (by omega)),
      (read_same _ _ (fun j lo hi => same j (by omega))).trans count,stored,ok.2⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
