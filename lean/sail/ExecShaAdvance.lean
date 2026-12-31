import ExecShaAbsorb

/-! Increase the input pointer by exactly the number of consumed bytes and leave the loop precisely when the source is exhausted. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers}
  {m a z : RAM} {s : Cpu} {start fuel sp ctx i : Nat}
  {ws : Array UInt32} {initial : Words} {input : Vector UInt32 16}
  {u : Registers} {p pc n k : Nat} {st : Extensions.StreamingSha.State} {xs ys : Bytes}

theorem Code.bump (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+27) w m)
    (live : Live domain v w pc sp ctx m p n st)
    (qty : w 19 = k) (count : k ≤ n) (bound : p+n < 2^64) :
    ∃ t, Live domain v t pc sp ctx m (p+k) (n-k) st ∧
      Link.AtPC text domain s (fuel+3) (if n-k = 0 then start+189 else start+30) t m := by
  have advanced := live.toCursor.bump count bound qty
  have fields (op : Alu) (r : Registers) :
      advanceRegs op r 8 = op.minus (r 8) (r 19) ∧ advanceRegs op r 11 = r 11 :=
    ⟨rfl,rfl⟩
  have remain := (fields rv w).1.symm.trans advanced.remaining
  refine ⟨advanceRegs rv w,⟨advanced,live.constants,live.state,(fields rv w).2.trans live.count⟩,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.advance]
  dsimp only
  rw [remain]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Code.receive (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+30) w m)
    (live : Live domain v w pc sp ctx m p n st)
    (src : SourceOp.Borrow domain m p xs) (safe : Separate sp ctx p xs.length)
    (amountEq : xs.length = chunkSize st n) (room : p+n < 2^64)
    (bound : st.count+n < 2^64)
    {post : Cpu → Prop}
    (resume : ∀ back f t a,
      Live domain v t pc sp ctx a (p+xs.length) (n-xs.length)
        (Extensions.StreamingSha.extend st xs) →
      Writes sp ctx a m →
      Link.AtPC text domain back f (if n-xs.length = 0 then start+189 else start+30) t a →
      Link.ThroughMemory text domain post back) :
    Link.ThroughMemory text domain post s := by
  have := live.state.used
  obtain ⟨_,u,cur,chosen,prior,next⟩ := code.chunk image hit live
  have size : u 19 = xs.length := chosen.trans amountEq.symm
  unfold chunkSize at amountEq
  have fits : st.pending.length+xs.length ≤ 64 := by omega
  refine code.transfer image next cur size (by omega) src safe ?_
  intro back t ready cover cursor amt used
  rw [prior] at cover cursor used
  obtain ⟨r,live',count,qty,receivedPC⟩ := code.record image ready cover cursor amt used
    live.state fits (by omega)
  obtain ⟨_,q,a,chunk,writes,qty',absorbed⟩ := code.absorb image receivedPC live' qty count
    live.constants live.state src fits (by omega)
  obtain ⟨out,advanced,exit⟩ := code.bump image absorbed chunk qty' (by omega) room
  exact resume back _ out a advanced writes exit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
