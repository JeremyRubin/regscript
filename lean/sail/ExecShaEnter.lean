import ExecShaCursor

/-! The zero-length fast path and initialization of the nested update frame. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers}
  {m a z : RAM} {s : Cpu} {start fuel sp ctx i : Nat}
  {ws : Array UInt32} {initial : Words} {input : Vector UInt32 16}
  {u : Registers} {p pc n k : Nat} {st : Extensions.StreamingSha.State} {xs ys : Bytes}

theorem short_extend (st : Extensions.StreamingSha.State) (xs : Bytes)
    (short : st.pending.length+xs.length < 64) :
    Extensions.StreamingSha.extend st xs = ⟨st.words,st.count+xs.length,st.pending++xs⟩ := by
  simp only [Extensions.StreamingSha.extend, consume, tail]
  rw [List.length_append, Nat.div_eq_of_lt short]
  rfl

theorem Code.noop (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m) (args : Args domain v pc m sp ctx p st []) :
    Answer text domain s v pc m sp ctx (Extensions.StreamingSha.extend st []) := by
  have := args.state.used
  rw [short_extend _ _ (by simp only [List.length_nil]; omega), List.append_nil, List.length_nil,
    Nat.add_zero]
  have zero : v 12 = 0 := args.length
  have next : Link.AtPC text domain s (fuel+1) (start+203) v m := by
    apply hit.then_segment image (by decide)
    rw [code.empty, if_pos zero]
    exact Link.Reaches.tail _ _ _ _
  have fits : address pc < 2^64 := args.link ▸ hit.fits 1 (by decide)
  refine .done ⟨fuel+1+1,v,m,?_,fun _ _ => rfl,args.state,Writes.refl _⟩
  apply next.then_segment image (by decide)
  rw [code.ret, args.link, target_aligned fits (by unfold address origin; omega), dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

def beginRAM (m : RAM) (sp ctx : Nat) :=
  storeLE (storeLE m 8 sp (ctx+35)) 8 (sp+8) (ctx+32)

theorem beginRAM.keep {j : Nat} (away : j < sp ∨ sp+16 ≤ j) :
    beginRAM m sp ctx j = m j := by
  unfold beginRAM
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

private theorem begin_fields (op : Alu) (w : Registers) (len : Nat) :
    let t := beginInputRegs op w len
    t 8 = op.plus (w 12) 0 ∧ t 9 = op.plus (w 11) 0 ∧ t 18 = op.plus (w 10) 0 ∧
    t 21 = op.plus (w 10) 32 ∧ t 22 = op.plus (w 2) 136 ∧ t 23 = op.plus (w 2) 328 ∧
    t 24 = op.plus 0 64 ∧ t 11 = len :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Code.enter (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m) (args : Args domain v pc m sp ctx p st xs)
    (nonempty : xs ≠ []) :
    ∃ n t a, Live domain v t pc sp ctx a p xs.length st ∧ Writes sp ctx a m ∧
      Link.AtPC text domain s n (start+30) t a := by
  have := args.space.above
  have := args.space.room
  have enter : Link.AtPC text domain s (fuel+1) (start+1) v m := by
    apply hit.then_segment image (by decide)
    rw [code.empty, args.length, if_neg (Nat.ne_of_gt (List.length_pos_iff.mpr nonempty))]
    exact Link.Reaches.tail _ _ _ _
  obtain ⟨frame, next⟩ := code.save image enter args
  let w := put v 2 sp
  let t := beginInputRegs rv w st.count
  let a := saved v sp m
  let b := beginRAM a sp ctx
  have init : Frame domain v t pc sp ctx b := by
    have old : Frame domain v w pc sp ctx b := frame.preserved (fun _ _ _ => rfl)
      (fun j lo hi => beginRAM.keep (by omega))
    unfold t beginInputRegs
    iterate 9 refine Frame.put ?_ _ _ (by decide)
    exact old
  have writes : Writes sp ctx b m := fun _ h _ =>
    (beginRAM.keep (by omega)).trans (saved.keep (by omega))
  have state := args.state.keep (a := b) (fun j lo hi =>
    (beginRAM.keep (by omega)).trans (saved.keep (by omega)))
  have ro := constantsKeep args.constants args.space.below (a := b)
    (fun j lo => writes j (by omega) (by omega))
  have ctx' : w 10 = ctx := args.context
  obtain ⟨len,src,context,buf,first,stop,full,count⟩ := begin_fields rv w st.count
  have clean (i : Nat) (ok : 0 < i ∧ i < 32) : rv.plus (v i) 0 = v i :=
    Nat.mod_eq_of_lt (hit.fits i ok)
  rw [show w 12 = v 12 from rfl, clean _ (by decide), args.length] at len
  rw [show w 11 = v 11 from rfl, clean _ (by decide), args.input] at src
  rw [show w 10 = v 10 from rfl, clean _ (by decide), args.context] at context
  rw [ctx',args.space.ctxAddr (by decide)] at buf
  rw [show w 2 = sp from rfl,args.space.stackAddr (by decide)] at first stop
  refine ⟨fuel+1+14+12,t,b,⟨⟨init,len,src,context,buf,first,stop,full,?_,?_⟩,ro,state,count⟩,
    writes,?_⟩
  · exact (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans (read_store _ _ _ _ (by omega))
  · exact read_store _ _ _ _ (by omega)
  have oldCount : readLE a 8 (ctx+96) = st.count :=
    (read_same _ _ (fun j lo hi => saved.keep (by omega))).trans args.state.count
  apply next.then_segment image (by decide)
  rw [code.beginInput, frame.stack, show put v 2 sp 10 = ctx from ctx']
  simp (disch := decide) only [args.space.stackAddr,args.space.ctxAddr]
  refine Link.Reaches.load (fun j lo hi => args.space.state j (by omega) (by omega)) oldCount ?_
  iterate 2 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
