import ExecShaResumePrefix

/-! The second bound check accounts for the payload. Only a successful nested update may advance the descriptor and decrement the count. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}
  {base : RAM} {n table ret : Nat}
  {out : Option Bytes}

theorem Code.feedItem (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (sha : Update.Code (loadLinked text 0) update)
    (hit : Link.AtPC text domain s fuel (start+192) w m)
    (cur : Cursor domain v w pc sp base m st framed table n)
    (data : Table domain v base table (xs::parts)) (remaining : w 21 = 2^61-st.count)
    (ok : st.count < 2^61) (ro : Constants domain base) (fits : v 16 < 2^64)
    (reject : 2^61 ≤ st.count+xs.length → out = none)
    (resume : ∀ back f t a, Link.AtPC text domain back f (start+198) t a →
      Cursor domain v t pc sp base a (Extensions.StreamingSha.extend st xs) framed table n →
      st.count+xs.length < 2^61 →
      Answer text domain back v pc base out) : Answer text domain s v pc base out := by
  have room := data.bound
  have := cur.stack.top
  have := cur.stack.fits
  obtain ⟨q,input,size,bytes,_,safe⟩ := data.head cur.toLive
  let r := partSpaceRegs w xs.length
  have ready : Cursor domain v r pc sp base m st framed table n :=
    cur.set 12 xs.length (by decide)
  have test : Link.AtPC text domain s (fuel+2)
      (if 2^61 ≤ st.count+xs.length then start+252 else start+194) r m := by
    apply hit.then_segment image (by decide)
    rw [code.partSpace,cur.slot,show rv.plus (table+8) 0 = table+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load data.lengthSlot size ?_
    dsimp only
    rw [remaining]
    by_cases fail : 2^61 ≤ st.count+xs.length
    · rw [if_pos fail, if_pos (show xs.length ≥ 2^61-st.count by omega)]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg fail, if_neg (show ¬ xs.length ≥ 2^61-st.count by omega)]
    exact Link.Reaches.tail _ _ _ _
  by_cases fail : 2^61 ≤ st.count+xs.length
  · rw [if_pos fail] at test
    rw [reject fail]
    exact code.fail image test ready.toFrame ready.writes fits
  rw [if_neg fail] at test
  let u := inputRegs rv r q
  have prep : Link.AtPC text domain s (fuel+2+2) (start+196) u m := by
    apply test.then_segment image (by decide)
    rw [code.input,ready.slot,
      show rv.plus (table+8) (2^64-8) = table by simp only [rv,add]; omega]
    exact Link.Reaches.load
      (fun j lo hi => data.mapped j lo (by simp only [List.length_cons]; omega))
      input (.tail _ _ _ _)
  let t := put u 1 (address (start+198))
  have call : Link.AtPC text domain s (fuel+2+2+2) update t m :=
    prep.then_tail image (by decide) (Replay.direct_call code.inputUpdate _)
  have active : Cursor domain v t pc sp base m st framed table n := by
    unfold t u inputRegs
    iterate 3 refine Cursor.set ?_ _ _ (by decide)
    exact ready
  have ctx : rv.plus (r 2) 72 = sp+72 := by rw [ready.ptr,ready.stack.addr (by decide)]
  refine active.toLive.invoke sha image call ro rfl ctx rfl rfl bytes safe (by omega) ?_
  intro back f w a returned live regs
  exact resume back f w a returned (active.keep live regs) (by omega)

theorem Code.advance (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+198) w m)
    (cur : Cursor domain v w pc sp base m st framed table (xs::parts).length)
    (data : Table domain v base table (xs::parts)) :
    ∃ t, Cursor domain v t pc sp base m st framed (table+16) parts.length ∧
      Link.AtPC text domain s (fuel+3)
        (if parts.length ≠ 0 then start+164 else start+201) t m := by
  have room := data.bound
  simp only [List.length_cons] at room
  have count : rv.plus (w 9) (2^64-1) = parts.length := by
    rw [cur.count,List.length_cons]
    simp only [rv,add]
    omega
  have ptr : rv.plus (w 22) 16 = table+16+8 := by
    rw [cur.slot]
    exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
  have fields (op : Alu) (r : Registers) :
      let t := nextRegs op r
      t 8 = r 8 ∧ t 9 = op.plus (r 9) (2^64-1) ∧ t 18 = r 18 ∧
      t 19 = r 19 ∧ t 20 = r 20 ∧ t 22 = op.plus (r 22) 16 :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,b,c,d,e,f⟩ := fields rv w
  let t := nextRegs rv w
  have next : Live domain v t pc sp base m st := by
    unfold t nextRegs
    iterate 2 refine Live.put ?_ _ _ (by decide)
    exact cur.toLive
  refine ⟨t,⟨next,a.trans cur.flags,b.trans count,c.trans cur.mask,d.trans cur.pending,
    e.trans cur.small,f.trans ptr⟩,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.next]
  dsimp only
  rw [count]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
