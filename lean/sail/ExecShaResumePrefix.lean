import ExecShaResumeLoop

/-! Write a complete little-endian length field and absorb it even for an empty element. Raw vectors bypass this prefix. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}
  {base : RAM} {n table ret : Nat}
  {out : Option Bytes}

def prefixBytes (framed : Bool) (xs : Bytes) :=
  if framed then ReleaseWords.word xs.length else []

theorem prefixLength (framed : Bool) (xs : Bytes) :
    (prefixBytes framed xs).length = if framed then 8 else 0 := by
  cases framed <;> simp [prefixBytes,ReleaseWords.word]

theorem Code.writePrefix (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+169) w m)
    (cur : Cursor domain v w pc sp base m st true table n)
    (data : Table domain v base table (xs::parts)) :
    let a := PolicyOp.WriteWord.storeBytes m (sp+176) xs.length 8
    ∃ t, Cursor domain v t pc sp base a st true table n ∧ t 21 = w 21 ∧
      t 1 = address (start+190) ∧ t 10 = sp+72 ∧ t 11 = sp+176 ∧
      t 12 = (ReleaseWords.word xs.length).length ∧
      Link.AtPC text domain s (fuel+19+2) update t a := by
  intro a
  have := data.bound
  have := cur.stack.fits
  have := cur.stack.top
  obtain ⟨_,_,len,_⟩ := data.head cur.toLive
  let r := frameRegs rv w xs.length
  let t := put r 1 (address (start+190))
  have prep : Link.AtPC text domain s (fuel+19) (start+188) r a := by
    apply hit.then_segment image (by decide)
    rw [code.frame,cur.ptr,cur.slot,show rv.plus (table+8) 0 = table+8 from Nat.mod_eq_of_lt (by omega)]
    simp (disch := decide) only [cur.stack.addr]
    refine Link.Reaches.load data.lengthSlot len ?_
    iterate 8 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  have call : Link.AtPC text domain s (fuel+19+2) update t a :=
    prep.then_tail image (by decide) (Replay.direct_call code.frameUpdate _)
  have kept : Cursor domain v t pc sp base a st true table n := by
    have loaded : Live domain v w pc sp base a st :=
      cur.toLive.scratch (fun i h => PolicyOp.WriteWord.storeBytes.keep (by omega))
    unfold t r frameRegs
    iterate 12 refine Cursor.set ?_ _ _ (by decide)
    exact cur.keep loaded (.refl _)
  have dst : rv.plus (w 2) 72 = sp+72 := by rw [cur.ptr,cur.stack.addr (by decide)]
  have src : rv.plus (w 2) 176 = sp+176 := by rw [cur.ptr,cur.stack.addr (by decide)]
  have size : rv.plus 0 8 = (ReleaseWords.word xs.length).length := by
    rw [show (ReleaseWords.word xs.length).length = 8 by simp [ReleaseWords.word]]
    rfl
  exact ⟨t,kept,rfl,rfl,dst,src,size,call⟩

theorem Code.feedPrefix (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (sha : Update.Code (loadLinked text 0) update)
    (hit : Link.AtPC text domain s fuel (start+164) w m)
    (cur : Cursor domain v w pc sp base m st framed table n)
    (data : Table domain v base table (xs::parts)) (ok : valid st)
    (ro : Constants domain base) (fits : v 16 < 2^64)
    (reject : 2^61 ≤ st.count+(prefixBytes framed xs).length → out = none)
    (resume : ∀ back f t a, Link.AtPC text domain back f (start+192) t a →
      Cursor domain v t pc sp base a (Extensions.StreamingSha.extend st (prefixBytes framed xs))
        framed table n →
      t 21 = 2^61-(st.count+(prefixBytes framed xs).length) →
      st.count+(prefixBytes framed xs).length < 2^61 →
      Answer text domain back v pc base out) : Answer text domain s v pc base out := by
  obtain ⟨r,after,room,free,next⟩ := code.roomLeft image hit cur ok
  have := cur.stack.fits
  have := cur.stack.top
  have := ok.1
  cases framed with
  | false =>
    have move : Link.AtPC text domain s (fuel+4+1) (start+192) (rawRegs rv r) m :=
      next.then_tail image (by decide) (code.raw rv r)
    have value : rv.plus (r 10) 0 = 2^61-st.count := by
      rw [room]
      exact Nat.mod_eq_of_lt (by omega)
    have unchanged : Extensions.StreamingSha.extend st (prefixBytes false xs) = st := by
      change Extensions.StreamingSha.extend st [] = _
      rw [Update.short_extend _ _ (by have := ok.2; simp only [List.length_nil]; omega),
        List.append_nil,List.length_nil,Nat.add_zero]
    rw [unchanged] at resume
    exact resume _ _ _ _ move (after.set 21 _ (by decide)) value ok.1
  | true =>
    rw [if_pos rfl] at next
    have check : Link.AtPC text domain s (fuel+4+1)
        (if st.count+8 < 2^61 then start+169 else start+252) r m := by
      apply next.then_segment image (by decide)
      rw [code.frameSpace,room,after.small]
      by_cases limit : st.count+8 < 2^61
      · rw [if_pos limit, if_neg (show ¬ 2^61-st.count < 9 by omega)]
        exact Link.Reaches.tail _ _ _ _
      rw [if_neg limit, if_pos (show 2^61-st.count < 9 by omega)]
      exact Link.Reaches.tail _ _ _ _
    have len : (ReleaseWords.word xs.length).length = 8 := by simp [ReleaseWords.word]
    by_cases limit : st.count+8 < 2^61
    · rw [if_pos limit] at check
      obtain ⟨t,active,held,link,ctx,src,size,call⟩ := code.writePrefix image check after data
      have bytes := PolicyOp.WriteWord.storeBytes.value (m := m) (p := sp+176) (n := xs.length)
        (by omega) (fun j lo hi => cur.stack.here j (by omega) (by omega))
      refine active.toLive.invoke sha image call ro link ctx src size bytes
        (fun _ => .inr (.inr (by omega))) (by omega) ?_
      intro back f u a returned state regs
      have exit := returned.then_tail image (by decide) (code.framed u)
      have prefixLen : (prefixBytes true xs).length = 8 := len
      exact resume _ _ _ _ exit (active.keep state regs)
        ((regs 21 rfl).trans (held.trans ((free limit).trans (by rw [prefixLen]))))
        (by rw [prefixLen]; exact limit)
    rw [if_neg limit] at check
    rw [reject (by rw [prefixLength]; simp only [↓reduceIte]; omega)]
    exact code.fail image check after.toFrame after.writes fits

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
