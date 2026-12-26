import Zstd.Sequence.StatesCode
import Link.Effects

/-! Execute the four stores of the sequence-state setup. The only
    frame write here is a stack slot for the recent-offset pointer. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def initialRegs (op : Alu) (w : Registers) :=
  lastFieldRegs op (fieldRegs op (fieldRegs op (alignedRegs op w) 13) 12)

def statesRAM (m : RAM) (stack recent ll off ml : Nat) :=
  storeLE (storeLE (storeLE (storeLE m 8 (stack+16) recent) 8 (stack+72) ll)
    8 (stack+80) off) 8 (stack+64) ml

def stateWord (op : Alu) (w : Registers) :=
  op.left (w 16) (op.mask (op.subWord 0 (w 14)) 7 % 64)

def stateTake (op : Alu) (word width : Nat) :=
  op.right (op.right word 1) (op.subWord (op.plus 0 63) width % 64)

def stateAfterLL (op : Alu) (w : Registers) := op.left (stateWord op w) (w 12 % 64)
def stateAfterOF (op : Alu) (w : Registers) := op.left (stateAfterLL op w) (w 11 % 64)

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {w : Registers}
  {m : RAM} {start fuel : Nat}

theorem StatesCode.run (code : StatesCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+913) w m)
    (stack : w 2+88 < 2^64) (frame : w 18+24 < 2^64) :
    Link.AtPC text domain s (fuel+24) (start+958) (initialRegs rv w)
      (statesRAM m (w 2) (w 18+24)
        (stateTake rv (stateWord rv w) (w 12))
        (stateTake rv (stateAfterLL rv w) (w 11))
        (stateTake rv (stateAfterOF rv w) (w 10))) := by
  let a := alignedRegs rv w
  let b := fieldRegs rv a 13
  let c := fieldRegs rv b 12
  let m₁ := storeLE m 8 (w 2+16) (w 18+24)
  let m₂ := storeLE m₁ 8 (w 2+72) (b 13)
  let m₃ := storeLE m₂ 8 (w 2+80) (c 12)
  have ptr : rv.plus (w 18) 24 = w 18+24 := Nat.mod_eq_of_lt frame
  have atA : Link.AtPC text domain s (fuel+8) (start+921) a m₁ := by
    apply hit.then_segment image (by decide)
    rw [code.align,show rv.plus (w 2) 16 = w 2+16 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store ptr (Link.Reaches.tail _ _ _ _)
  have atB : Link.AtPC text domain s (fuel+13) (start+926) b m₂ := by
    apply atA.then_segment image (k := 5) (by decide)
    rw [code.ll,show rv.plus (a 2) 72 = w 2+72 from Nat.mod_eq_of_lt
      (show w 2+72 < 2^64 by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have atC : Link.AtPC text domain s (fuel+18) (start+931) c m₃ := by
    apply atB.then_segment image (k := 5) (by decide)
    rw [code.off,show rv.plus (b 2) 80 = w 2+80 from Nat.mod_eq_of_lt
      (show w 2+80 < 2^64 by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  apply atC.then_segment image (k := 6) (by decide)
  rw [code.ml,show rv.plus (c 2) 64 = w 2+64 from Nat.mod_eq_of_lt
    (show w 2+64 < 2^64 by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

theorem initialRegs.values (op : Alu) (w : Registers) :
    let r := initialRegs op w
    r 31 = op.subWord (w 15) (w 13) ∧ r 15 = op.plus 0 63 ∧ r 20 = 4096 ∧
    r 25 = op.plus 0 64 ∧ ∀ i, i ∉ [10,11,12,13,14,15,20,25,31] → r i = w i := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [initialRegs,lastFieldRegs,fieldRegs,alignedRegs,put,show 12+1 = 13 from rfl,
    show 13+1 = 14 from rfl,show 12-1 = 11 from rfl,show 13-1 = 12 from rfl,free,↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
