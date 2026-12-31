import ExecShaEnter
import ExecShaRecord

/-! Only a full pending block enters compression. A shorter suffix remains available to the next update. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers}
  {m a z : RAM} {s : Cpu} {start fuel sp ctx i : Nat}
  {ws : Array UInt32} {initial : Words} {input : Vector UInt32 16}
  {u : Registers} {p pc n k : Nat} {st : Extensions.StreamingSha.State} {xs ys : Bytes}

theorem full_extend (st : Extensions.StreamingSha.State) (xs : Bytes)
    (full : st.pending.length+xs.length = 64) :
    Extensions.StreamingSha.extend st xs =
      ⟨Extensions.StreamingSha.step st.words (block (st.pending++xs) 0),st.count+xs.length,[]⟩ := by
  have size : (st.pending++xs).length = 64 := (List.length_append).trans full
  simp only [Extensions.StreamingSha.extend,consume,tail,size]
  rw [List.drop_eq_nil_of_le (by omega)]
  rw [show List.range (64/64) = [0] by decide, List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil]

theorem Code.absorb (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if st.pending.length+xs.length = 64 then
      start+44 else start+27) w (received m ctx p st xs))
    (cursor : Cursor domain v w pc sp ctx (received m ctx p st xs) p n)
    (qty : w 19 = xs.length) (count : w 11 = st.count+xs.length)
    (ro : Constants domain m) (state : Context domain m ctx st)
    (src : SourceOp.Borrow domain m p xs) (fits : st.pending.length+xs.length ≤ 64)
    (bound : st.count+xs.length < 2^64) :
    ∃ f t a, Live domain v t pc sp ctx a p n (Extensions.StreamingSha.extend st xs) ∧
      Writes sp ctx a m ∧ t 19 = xs.length ∧ Link.AtPC text domain s f (start+27) t a := by
  let a := received m ctx p st xs
  have frame := cursor.space
  have := frame.above
  have := frame.room
  have := state.used
  have pending := received.buf frame state src fits
  have before : Stored a ctx st.words :=
    state.words.keep (fun j lo hi => received.keep fits (by omega))
  have len : readLE a 8 (ctx+96) = st.count+xs.length := read_store _ _ _ _ bound
  have writes : Writes sp ctx a m := fun j _ away => received.keep fits (by omega)
  have constants := constantsKeep ro frame.below (a := a)
    (fun j h => writes j (by omega) (by omega))
  by_cases full : st.pending.length+xs.length = 64
  · rw [if_pos full] at hit
    obtain ⟨f,t,b,regs,nbytes,buf,cap,same,words,next⟩ := code.compress image hit frame constants
      (by rw [List.length_append,full]) pending before cursor.stack cursor.context cursor.first
      cursor.stop cursor.readPtr cursor.ptr (by rw [count]; exact bound)
    have regs' := cursor.toFrame.compressed regs same
    have cur := cursor.change regs' regs buf cap (fun j lo hi => same j (by omega) (by omega))
    have len' : readLE b 8 (ctx+96) = st.count+xs.length :=
      (read_same _ _ (fun j lo hi => same j (by omega) (by omega))).trans len
    have outside : Writes sp ctx b a := fun j free away => same j (by omega) (by omega)
    have keys := constantsKeep constants frame.below (a := b)
      (fun j h => outside j (by omega) (by omega))
    rw [full_extend st xs full]
    refine ⟨f,t,b,⟨cur,keys,⟨words,len',?_,?_⟩,nbytes.trans count⟩,outside.trans writes,
      (regs 19 (by decide)).trans qty,next⟩
    · exact ⟨by simp only [List.length_nil]; omega,fun i lo hi => by
        simp only [List.length_nil] at hi; omega,by simp⟩
    · change 0 = (st.count+xs.length) % 64
      omega
  rw [if_neg full] at hit
  rw [short_extend _ _ (by omega)]
  exact ⟨fuel,w,a,⟨cursor,constants,⟨before,len,pending,by
      change (st.pending++xs).length = (st.count+xs.length)%64
      rw [List.length_append]
      omega⟩,count⟩,writes,qty,hit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
