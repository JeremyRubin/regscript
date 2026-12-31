import ExecShaResumeFrame

/-! Save the live caller and clear the continuation scratch. A short state is rejected before the first byte is read. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}

structure Params (v : Registers) (sp : Nat) (m : RAM) : Prop where
  out : readLE m 8 (sp+8) = v 16
  final : readLE m 8 (sp+16) = v 14
  table : readLE m 8 (sp+24) = v 12
  framed : readLE m 8 (sp+32) = v 15
  size : readLE m 8 (sp+40) = v 11

theorem Params.keep (params : Params v sp m)
    (same : ∀ i, sp+8 ≤ i → i < sp+48 → a i = m i) : Params v sp a := by
  constructor
  · exact (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans params.out
  · exact (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans params.final
  · exact (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans params.table
  · exact (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans params.framed
  · exact (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans params.size

def savedRAM (v : Registers) (sp : Nat) (m : RAM) := applyStores (Spill.saves v sp slots) m

theorem savedRAM.keep {j : Nat} (away : j < sp+184 ∨ sp+288 ≤ j) :
    savedRAM v sp m j = m j := by
  apply Spill.untouched_byte
  intro x present
  have := slots.inside x present
  omega

def paramsRAM (v : Registers) (sp : Nat) (m : RAM) :=
  let m := storeLE m 8 (sp+32) (v 15)
  let m := storeLE m 8 (sp+40) (v 11)
  let m := storeLE m 8 (sp+24) (v 12)
  let m := storeLE m 8 (sp+16) (v 14)
  storeLE m 8 (sp+8) (v 16)

theorem paramsRAM.keep {j : Nat} (away : j < sp+8 ∨ sp+48 ≤ j) :
    paramsRAM v sp m j = m j := by
  unfold paramsRAM
  iterate 5 refine (store_outside _ _ _ _ _ (by omega)).trans ?_
  rfl

theorem paramsRAM.fields (v : Registers) (sp : Nat) (m : RAM) (fits : ∀ i, v i < 2^64) :
    Params v sp (paramsRAM v sp m) := by
  unfold paramsRAM
  constructor
  · exact read_store _ _ _ _ (fits 16)
  · iterate 1 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (fits 14)
  · iterate 2 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (fits 12)
  · iterate 4 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (fits 15)
  · iterate 3 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (fits 11)

theorem Code.enter (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m)
    (args : Args domain v pc m saved parts finish framed) (spEq : v 2 = sp+288) :
    ∃ t, Frame domain v t pc sp (savedRAM v sp m) ∧ t 9 = v 13 ∧ t 10 = v 10 ∧
      t 11 = v 11 ∧ t 12 = v 12 ∧ t 14 = v 14 ∧ t 15 = v 15 ∧ t 16 = v 16 ∧
      Link.AtPC text domain s (fuel+14+3)
        (if saved.length < 40 then start+252 else start+17) t (savedRAM v sp m) := by
  have := args.room
  have := args.fits 2
  have low := args.below
  unfold Sha.base at low
  have stack : Stack domain v pc sp := by
    refine ⟨spEq,args.fits 2,args.link,by omega,?_⟩
    rw [show sp-432 = Sha.base v by unfold Sha.base; omega]
    exact args.stack
  let r := put v 2 sp
  have frame : Frame domain v r pc sp (savedRAM v sp m) :=
    ⟨stack,rfl,fun _ _ ne _ => if_neg ne,
      Link.saved_words (size := 288) args.fits (fun x h => (slots.inside x h).2) (by decide)⟩
  have pushed : Link.AtPC text domain s (fuel+14) (start+14) r (savedRAM v sp m) := by
    apply hit.then_segment image (by decide)
    rw [code.push]
    dsimp only
    rw [show rv.plus (v 2) (2^64-288) = sp by simp only [rv,add]; omega]
    exact Link.Reaches.save (size := 288) (by omega) (fun x h => (slots.inside x h).2)
      (Link.Reaches.tail _ _ _ _)
  let t := lengthRegs rv r
  have live : Frame domain v t pc sp (savedRAM v sp m) := by
    unfold t lengthRegs
    iterate 2 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have count : rv.plus (v 13) 0 = v 13 := Nat.mod_eq_of_lt (args.fits 13)
  refine ⟨t,live,count,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  apply pushed.then_segment image (by decide)
  rw [code.length]
  dsimp only
  rw [show r 11 = saved.length from args.size, show rv.plus 0 40 = 40 from rfl]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Code.clearState (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+17) w (savedRAM v sp m))
    (frame : Frame domain v w pc sp (savedRAM v sp m)) (fits : ∀ i, v i < 2^64)
    (count : w 9 = v 13) (src : w 10 = v 10) (len : w 11 = v 11)
    (table : w 12 = v 12) (final : w 14 = v 14) (framed : w 15 = v 15) (out : w 16 = v 16)
    {post : Cpu → Prop}
    (resume : ∀ back t a, Ready back t (ptr (start+28)) → Covers back a domain →
      Frame domain v t pc sp a → Params v sp a → Writes sp a m →
      t 9 = v 13 → t 18 = v 10 → Link.ThroughMemory text domain post back) :
    Link.ThroughMemory text domain post s := by
  have := frame.stack.top
  have := frame.stack.fits
  let b := paramsRAM v sp (savedRAM v sp m)
  let r := prepareRegs rv w
  let u := put r 1 (address (start+28))
  have prep : Link.AtPC text domain s (fuel+9) (start+26) r b := by
    apply hit.then_segment image (by decide)
    rw [code.prepare,frame.ptr,framed,len,table,final,out]
    simp (disch := decide) only [frame.stack.addr]
    iterate 5 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  have call : Link.AtPC text domain s (fuel+9+2) 49153 u b :=
    prep.then_tail image (by decide) (Replay.direct_call code.clear _)
  have active : Frame domain v u pc sp b := by
    unfold u r prepareRegs
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact frame.keep (fun j lo hi => paramsRAM.keep (by omega))
  have savedPtr : u 18 = v 10 := by
    change rv.plus (w 10) 0 = _
    rw [src]
    exact Nat.mod_eq_of_lt (fits _)
  have dest : u 10 = sp+88 := by
    change rv.plus (w 2) 88 = _
    rw [frame.ptr,frame.stack.addr (by decide)]
  have size : u 12 = 80 := rfl
  have abi : Link.FillCall domain u (start+28) :=
    ⟨rfl,by omega,fun i lo hi => frame.stack.here i (by omega) (by omega)⟩
  refine .fill call abi ?_
  intro back t ready cover regs
  let a := Link.fillBytes b (u 10) (u 11) (u 12)
  have keep (j : Nat) (away : j < sp+88 ∨ sp+168 ≤ j) : a j = b j := if_neg (by omega)
  exact resume back t a ready cover (active.resume regs (fun j lo hi => keep j (by omega)))
    ((paramsRAM.fields _ _ _ fits).keep (fun j lo hi => keep j (by omega)))
    (fun j h => (keep j (by omega)).trans ((paramsRAM.keep (by omega)).trans (savedRAM.keep (by omega))))
    ((regs 9 (by decide) rfl).trans count) ((regs 18 (by decide) rfl).trans savedPtr)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
