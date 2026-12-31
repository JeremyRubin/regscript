import ExecExtensionTrimFrame
import ExecExtensionTrimFields

namespace RegScript.RV64.SailProof.ExtensionOp.Trim

noncomputable section

open Verifier

set_option maxRecDepth 1024
set_option maxHeartbeats 360000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {rowPtr first cap count front back pool banks id : Nat} {values : UInt8 → Option Bytes}


private theorem resultHeld (w : Registers) (first cap : Nat) :
    Preserved w (result rv w first cap) := by
  unfold result
  iterate 8 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .refl _

private theorem wrapHeld (w : Registers) : Preserved w (wrap rv w) := by
  unfold wrap
  iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .refl _

def written (m : RAM) (rowPtr pos left : Nat) :=
  storeLE (storeLE m 4 (rowPtr+8) pos) 4 (rowPtr+12) left

theorem Code.storeRow (code : Code (loadLinked text 0) start word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+48) w a)
    (bank : Bank domain v rowPtr first cap count a)
    (target : w 18 = rowPtr) (n : w 14 = count) (f : w 13 = front) (b : w 10 = back)
    (valid : Valid first cap count front back) :
    Link.AtPC text domain s (fuel+11) (if count = back+front then start+60 else start+59)
      (result rv w first cap) (written a rowPtr (first+front) (count-front-back)) := by
  have := valid.pre
  have := valid.post
  have := bank.room
  have := bank.afterStack
  have := bank.away
  have := bank.pos
  have := bank.live
  have := bank.limit
  let left := count-front-back
  let z := written a rowPtr (first+front) left
  let t := result rv w first cap
  have low : first+front < 2^32 := by omega
  have small : left < 2^32 := by unfold left; omega
  have step (off : Nat) (ok : off < 24) : rv.plus (w 18) off = rowPtr+off := by
    rw [target]; exact Nat.mod_eq_of_lt (by omega)
  have mapped (off : Nat) (ok : off+4 ≤ 24) : Mapped domain 4 (rowPtr+off) :=
    fun k lo hi => bank.mapped k (by omega) (by omega)
  obtain ⟨one,capacity,total,pos,remaining,size',sum,slot⟩ := valid.resultFields n f b
  have next : Link.AtPC text domain s (fuel+11)
      (if count = back+front then start+60 else start+59) t z := by
    apply hit.then_segment image (by decide)
    rw [code.update,step 8 (by decide),step 4 (by decide)]
    refine Link.Reaches.load (mapped 8 (by decide)) bank.start <|
      Link.Reaches.load (mapped 4 (by decide)) bank.size ?_
    dsimp only
    rw [step 12 (by decide),pos,remaining,size',sum]
    refine Link.Reaches.store (Nat.mod_eq_of_lt low) <| Link.Reaches.store (Nat.mod_eq_of_lt small) ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  exact next

theorem Code.adjust (code : Code (loadLinked text 0) start word)
    (image : Link.Image text) (next : Link.AtPC text domain s fuel
      (if count = back+front then start+60 else start+59) t (written a rowPtr (first+front) (count-front-back)))
    (valid : Valid first cap count front back)
    (room : rowPtr+24 ≤ 2^64)
    (slot : t 18 = rowPtr) (size' : t 15 = count) (sum : t 16 = back+front)
    (total : t 12 = back+front) (pos : t 13 = first+front) (capacity : t 11 = cap) :
    let left := count-front-back
    ∃ n u r, Link.AtPC text domain s n (start+40) u r ∧ Preserved t u ∧ u 10 = t 10 ∧
      readLE r 4 (rowPtr+8) = keptStart first cap front left ∧
      readLE r 4 (rowPtr+12) = left ∧
      ∀ i, i < rowPtr+8 ∨ rowPtr+16 ≤ i → r i = a i := by
  have := valid.pos
  have := valid.live
  have := valid.limit
  have := valid.pre
  have := valid.post
  let left := count-front-back
  let index := keptStart first cap front left
  let z := written a rowPtr (first+front) left
  have low : first+front < 2^32 := by omega
  have small : left < 2^32 := by unfold left; omega
  have newIndex : index < 2^32 := by
    unfold index keptStart Deque.index
    split
    · omega
    split <;> omega
  have offset : rv.plus (t 18) 8 = rowPtr+8 := by
    rw [slot]; exact Nat.mod_eq_of_lt (by omega)
  have same (i : Nat) (away : i < rowPtr+8 ∨ rowPtr+16 ≤ i) : z i = a i := by
    unfold z written
    rw [store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]
  have lenEq : readLE z 4 (rowPtr+12) = left := read_store _ _ _ _ small
  let Done := ∃ n u r, Link.AtPC text domain s n (start+40) u r ∧ Preserved t u ∧ u 10 = t 10 ∧
      readLE r 4 (rowPtr+8) = index ∧ readLE r 4 (rowPtr+12) = left ∧
      ∀ i, i < rowPtr+8 ∨ rowPtr+16 ≤ i → r i = a i
  have fixHead {k : Nat} (hit : Link.AtPC text domain s k (start+60) t z)
      (wraps : count = back+front ∨ cap ≤ first+front) : Done := by
    let r := storeLE z 4 (rowPtr+8) index
    have ready : Link.AtPC text domain s (k+7) (start+40) (wrap rv t) r := by
      apply hit.then_segment image (by decide)
      rw [code.finish,offset]
      exact Link.Reaches.store (valid.wrapped (w := t) size' total pos capacity wraps) (Link.Reaches.tail _ _ _ _)
    exact ⟨_,_,r,ready,wrapHeld _,rfl,read_store _ _ _ _ newIndex,
      (read_disjoint z 4 (rowPtr+8) index 4 (rowPtr+12) (by omega)).trans lenEq,
      fun i away => (store_outside z 4 (rowPtr+8) index i (by omega)).trans (same i away)⟩
  change Done
  by_cases empty : count = back+front
  · rw [if_pos empty] at next
    exact fixHead next (.inl empty)
  rw [if_neg empty] at next
  have test := code.test t
  rw [show t 13 = first+front from pos,show t 11 = cap from capacity] at test
  by_cases nowrap : first+front < cap
  · rw [if_pos nowrap] at test
    have eq : index = first+front := by
      unfold index keptStart left
      rw [if_neg (by omega),Deque.index,if_pos nowrap]
    exact ⟨_,_,z,next.then_tail image (by decide) test,.refl _,rfl,
      (by
        unfold z written
        rw [read_disjoint _ 4 (rowPtr+12) _ 4 (rowPtr+8) (by omega),
          read_store _ _ _ _ low, eq]),lenEq,same⟩
  rw [if_neg nowrap] at test
  exact fixHead (next.then_tail image (by decide) test) (.inr (by omega))
theorem Code.updateRow (code : Code (loadLinked text 0) start word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+48) w a)
    (h : State domain v w pc p len m a bs)
    (bank : Bank domain v rowPtr first cap count m) (apart : rowPtr+24 ≤ p ∨ p+len ≤ rowPtr)
    (target : w 18 = rowPtr) (n : w 14 = count) (f : w 13 = front) (b : w 10 = back)
    (pre : front ≤ count) (post : back ≤ count-front) :
    Result text domain s v pc p len rowPtr m bs (checked first cap count front back) := by
  have valid : Valid first cap count front back := ⟨bank.pos,bank.live,bank.limit,pre,post⟩
  have := bank.room
  have := bank.afterStack
  have := bank.away
  have next := code.storeRow image hit (bank.keep h.same) target n f b valid
  obtain ⟨one,capacity,total,pos,_,size',sum,slot⟩ := valid.resultFields n f b
  obtain ⟨_,u,r,atEnd,held,status,startEq,countEq,keep⟩ :=
    code.adjust image next valid bank.room (slot.trans target) size' sum total pos capacity
  have fixed : Preserved w u := (resultHeld w first cap).trans held
  have frame := h.toFrame.keep (a := r) (fun i _ q => fixed i q) (fun i lo hi => keep i (by omega))
  obtain ⟨x,saved,ok,complete⟩ := frame.finish (start := start+40) code.pop image atEnd h.fits
  rw [checked,if_pos ⟨pre,post⟩]
  exact ⟨_,x,r,saved,ok.trans (status.trans one),complete,startEq,countEq,
    h.data.keep (fun i inside => keep i (by omega)),
    fun i scratch cursor away => (keep i away).trans (h.same i scratch cursor)⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Trim
