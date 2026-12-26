import Link.Image
import Link.Effects

/-! A nonfinal sequence must have enough bits for all three state
transitions. The previous lookahead is reusable only when the old
and new requests together fit the 57 guaranteed bits. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def transitionWidths (op : Alu) (w : Registers) (ll off ml : Nat) :=
  let v := put (put (put w 5 ll) 17 off) 16 ml
  let subtotal := op.plus off ll
  put (put v 11 subtotal) 11 (op.plus subtotal ml)

def transitionBudget (op : Alu) (w : Registers) :=
  let v := put w 1 (op.plus (w 31) 0)
  put (put v 7 (op.plus (w 7) (w 11))) 29 (op.plus 0 58)

structure TransitionBudgetCode (code : List Insn) (start : Nat) : Prop where
  widths : ∀ op w, runSegment code op 6 (start+1062) w =
    .read 1 (op.plus (w 15) 3) fun ll =>
    .read 1 (op.plus (w 12) 3) fun off =>
    .read 1 (op.plus (w 14) 3) fun ml =>
      let v := transitionWidths op w ll off ml
      if w 31 < v 11 then .tail (address (start+502)) v else .tail (address (start+1068)) v
  budget : ∀ op w, runSegment code op 4 (start+1068) w =
    let v := transitionBudget op w
    if v 7 < v 29 then .tail (address (start+1100)) v else .tail (address (start+1072)) v

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {fuel start ll off ml : Nat}

theorem TransitionBudgetCode.run (code : TransitionBudgetCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+1062) w m)
    (llAddr : w 15+3 < 2^64) (llByte : Mapped domain 1 (w 15+3))
    (llRead : readLE m 1 (w 15+3) = ll)
    (offAddr : w 12+3 < 2^64) (offByte : Mapped domain 1 (w 12+3))
    (offRead : readLE m 1 (w 12+3) = off)
    (mlAddr : w 14+3 < 2^64) (mlByte : Mapped domain 1 (w 14+3))
    (mlRead : readLE m 1 (w 14+3) = ml)
    (llSmall : ll ≤ 9) (offSmall : off ≤ 9) (mlSmall : ml ≤ 9)
    (used : w 7 ≤ 49) (left : w 31 < 2^31) :
    ∃ r, r 5 = ll ∧ r 11 = ll+off+ml ∧ r 16 = ml ∧ r 17 = off ∧
      (∀ i, i ∉ [1,5,7,11,16,17,29] → r i = w i) ∧
      if w 31 < ll+off+ml then
        r 1 = w 1 ∧ r 7 = w 7 ∧ r 29 = w 29 ∧
        Link.AtPC text domain s (fuel+6) (start+502) r m
      else
        r 1 = w 31 ∧ r 7 = w 7+(ll+off+ml) ∧ r 29 = 58 ∧
        Link.AtPC text domain s (fuel+10)
          (if w 7+(ll+off+ml) < 58 then start+1100 else start+1072) r m := by
  let t := transitionWidths rv w ll off ml
  have width : t 11 = ll+off+ml := by
    change add (add off ll) ml = _
    unfold add
    omega
  have test : Link.AtPC text domain s (fuel+6)
      (if w 31 < ll+off+ml then start+502 else start+1068) t m := by
    apply hit.then_segment image (by decide)
    rw [code.widths,show rv.plus (w 15) 3 = w 15+3 from Nat.mod_eq_of_lt llAddr,
      show rv.plus (w 12) 3 = w 12+3 from Nat.mod_eq_of_lt offAddr,
      show rv.plus (w 14) 3 = w 14+3 from Nat.mod_eq_of_lt mlAddr]
    refine Link.Reaches.load llByte llRead (Link.Reaches.load offByte offRead
      (Link.Reaches.load mlByte mlRead ?_))
    dsimp only
    rw [show transitionWidths rv w ll off ml 11 = ll+off+ml from width]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases short : w 31 < ll+off+ml
  · rw [if_pos short] at test
    refine ⟨t,rfl,width,rfl,rfl,?_,by rw [if_pos short]; exact ⟨rfl,rfl,rfl,test⟩⟩
    intro i free
    simp at free
    simp only [t,transitionWidths,put,free,↓reduceIte]
  rw [if_neg short] at test
  let r := transitionBudget rv t
  have saved : r 1 = w 31 := Nat.mod_eq_of_lt (show w 31 < 2^64 by omega)
  have total : r 7 = w 7+(ll+off+ml) := by
    change add (w 7) (t 11) = _
    rw [width]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨r,rfl,width,rfl,rfl,?_,?_⟩
  · intro i free
    simp at free
    simp only [r,transitionBudget,t,transitionWidths,put,free,↓reduceIte]
  rw [if_neg short]
  refine ⟨saved,total,rfl,?_⟩
  have branch := code.budget rv t
  dsimp only at branch
  rw [show transitionBudget rv t 7 = w 7+(ll+off+ml) from total,
    show transitionBudget rv t 29 = 58 from rfl] at branch
  split <;> split at branch <;> first | contradiction | exact test.then_tail image (by decide) branch

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
