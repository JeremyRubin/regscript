import ExecShaTransfer

/-! The pending buffer grows by one memcpy. The following count update reads the old length before storing the exact new one. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers}
  {m a z : RAM} {s : Cpu} {start fuel sp ctx i : Nat}
  {ws : Array UInt32} {initial : Words} {input : Vector UInt32 16}
  {u : Registers} {p pc n k : Nat} {st : Extensions.StreamingSha.State} {xs ys : Bytes}

def received (m : RAM) (ctx p : Nat) (st : Extensions.StreamingSha.State) (xs : Bytes) :=
  storeLE (copyRAM m ctx p st.pending.length xs.length) 8 (ctx+96) (st.count+xs.length)

theorem received.keep {j : Nat} (fits : st.pending.length+xs.length ≤ 64)
    (away : j < ctx+32 ∨ ctx+104 ≤ j) : received m ctx p st xs j = m j :=
  (store_outside _ _ _ _ _ (by omega)).trans (copyRAM.keep fits (by omega))

theorem received.buf (frame : Space domain sp ctx) (prior : Context domain m ctx st)
    (src : SourceOp.Borrow domain m p xs) (fits : st.pending.length+xs.length ≤ 64) :
    SourceOp.Borrow domain (received m ctx p st xs) (ctx+32) (st.pending++xs) := by
  have := frame.room
  have copy : SourceOp.Borrow domain (copyRAM m ctx p st.pending.length xs.length)
      (ctx+32) (st.pending++xs) := by
    refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
    · rw [List.length_append]
      exact fun k lo hi => frame.state k (by omega) (by omega)
    intro j b found
    by_cases inside : j < st.pending.length
    · rw [List.getElem?_append_left inside] at found
      rw [readLE, copyRAM, Link.moveBytes, if_neg (by omega)]
      exact prior.pending.bytes _ _ found
    rw [List.getElem?_append_right (by omega)] at found
    have live := (List.getElem?_eq_some_iff.mp found).choose
    rw [show ctx+32+j = ctx+32+st.pending.length+(j-st.pending.length) by omega,
      readLE, copyRAM, Link.moveBytes.read _ live]
    exact src.bytes _ _ found
  exact copy.keep (fun j lo hi => store_outside _ _ _ _ _ (by rw [List.length_append] at hi; omega))

theorem Code.record (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (ready : Ready s w (ptr (start+39)))
    (cover : Covers s (copyRAM m ctx p st.pending.length xs.length) domain)
    (cursor : Cursor domain v w pc sp ctx (copyRAM m ctx p st.pending.length xs.length) p n)
    (qty : w 19 = xs.length) (used : w 20 = st.pending.length)
    (state : Context domain m ctx st) (fits : st.pending.length+xs.length ≤ 64)
    (bound : st.count+xs.length < 2^64) :
    ∃ t, Cursor domain v t pc sp ctx (received m ctx p st xs) p n ∧
      t 11 = st.count+xs.length ∧ t 19 = xs.length ∧
      Link.AtPC text domain s 5 (if st.pending.length+xs.length = 64 then start+44 else start+27)
        t (received m ctx p st xs) := by
  have := cursor.space.above
  have count : readLE (copyRAM m ctx p st.pending.length xs.length) 8 (ctx+96) = st.count :=
    (read_same _ _ (fun j lo hi => copyRAM.keep fits (by omega))).trans state.count
  have saved : Cursor domain v w pc sp ctx (received m ctx p st xs) p n :=
    cursor.restore (fun _ _ _ => rfl) (fun j lo hi => store_outside _ _ _ _ _ (by omega))
  let t := lengthRegs rv w st.count
  have cur : Cursor domain v t pc sp ctx (received m ctx p st xs) p n := by
    unfold t lengthRegs
    iterate 3 refine Cursor.set ?_ _ _ (by decide)
    exact saved
  have newCount : rv.plus (w 19) st.count = st.count+xs.length := by
    rw [qty]
    exact (Nat.mod_eq_of_lt (by omega)).trans (Nat.add_comm _ _)
  have total : rv.plus (w 19) (w 20) = st.pending.length+xs.length := by
    rw [qty,used]
    exact (Nat.mod_eq_of_lt (by omega)).trans (Nat.add_comm _ _)
  refine ⟨t,cur,newCount,qty,?_⟩
  apply image.segment (by decide) ready cover
  rw [code.length,cursor.context,cursor.space.ctxAddr (by decide)]
  refine Link.Reaches.load (fun j lo hi => cursor.space.state j (by omega) (by omega)) count ?_
  have regs (op : Alu) : lengthRegs op w st.count =
      put (put (put w 10 st.count) 11 (op.plus (w 19) st.count)) 20 (op.plus (w 19) (w 20)) := rfl
  simp only [regs,total,newCount,cursor.full]
  refine Link.Reaches.store rfl ?_
  by_cases full : st.pending.length+xs.length = 64
  · rw [if_neg (show ¬ st.pending.length+xs.length ≠ 64 from fun h => h full), if_pos full]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos full, if_neg full]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
