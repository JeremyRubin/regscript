import Zstd.Sequence.TransitionFieldsCode
import Link.Effects

/-! The three bases are unsigned halfwords. All are loaded before
the first store, and the offset index is stored last. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def transitionRAM (m : RAM) (stack ll off ml : Nat) :=
  storeLE (storeLE (storeLE m 8 (stack+72) ll) 8 (stack+64) ml) 8 (stack+80) off

def transitionIndex (op : Alu) (word width base : Nat) :=
  op.plus (op.right (op.right word 1) (op.xor width (2^64-1) % 64)) base

def transitionRegs (op : Alu) (w : Registers) (ll off ml : Nat) :=
  transitionSave op (transitionTake op (transitionBases w ll off ml))

theorem transitionRegs.values (op : Alu) (w : Registers) (ll off ml : Nat) :
    let a := op.left (w 6) (w 5 % 64)
    let b := op.left a (w 16 % 64)
    let r := transitionRegs op w ll off ml
    r 15 = transitionIndex op (w 6) (w 5) ll ∧ r 14 = transitionIndex op a (w 16) ml ∧
    r 12 = transitionIndex op b (w 17) off ∧ r 31 = op.subWord (w 31) (w 11) ∧
    ∀ i, i ∉ [5,6,7,12,14,15,16,17,28,31] → r i = w i := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [transitionRegs,transitionSave,transitionTake,transitionBases,put,free,↓reduceIte]

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {fuel start ll off ml : Nat}

theorem TransitionFieldsCode.run (code : TransitionFieldsCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+1123) w m)
    (stack : w 2+88 < 2^64)
    (llAddr : w 15 < 2^64) (llRow : Mapped domain 2 (w 15)) (llRead : readLE m 2 (w 15) = ll)
    (offAddr : w 12 < 2^64) (offRow : Mapped domain 2 (w 12)) (offRead : readLE m 2 (w 12) = off)
    (mlAddr : w 14 < 2^64) (mlRow : Mapped domain 2 (w 14)) (mlRead : readLE m 2 (w 14) = ml) :
    let r := transitionRegs rv w ll off ml
    Link.AtPC text domain s (fuel+21) (start+1144) r (transitionRAM m (w 2) (r 15) (r 12) (r 14)) := by
  let t := transitionBases w ll off ml
  have bases : Link.AtPC text domain s (fuel+3) (start+1126) t m := by
    apply hit.then_segment image (by decide)
    rw [code.bases,show rv.plus (w 15) 0 = w 15 from Nat.mod_eq_of_lt llAddr,
      show rv.plus (w 14) 0 = w 14 from Nat.mod_eq_of_lt mlAddr,
      show rv.plus (w 12) 0 = w 12 from Nat.mod_eq_of_lt offAddr]
    exact Link.Reaches.load llRow llRead (Link.Reaches.load mlRow mlRead
      (Link.Reaches.load offRow offRead (Link.Reaches.tail _ _ _ _)))
  let v := transitionTake rv t
  have fields : Link.AtPC text domain s (fuel+14) (start+1137) v m :=
    bases.then_tail image (by decide) (code.take rv t)
  intro r
  apply fields.then_segment image (k := 7) (by decide)
  rw [code.save,show v 2 = w 2 from rfl,
    show rv.plus (w 2) 72 = w 2+72 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (w 2) 64 = w 2+64 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (w 2) 80 = w 2+80 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.store rfl
    (Link.Reaches.tail _ _ _ _)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
