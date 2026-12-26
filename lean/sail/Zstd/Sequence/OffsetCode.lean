import Link.Image
import Link.Effects

/-! Look up the offset symbol for this sequence. The two shifts
    zero-extend the index and scale it by the four-byte row size.
    Offset codes greater than 17 branch to the common rejection path. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def offsetRow (op : Alu) (index base : Nat) :=
  op.plus base (op.right (op.left index 32) 30)

def offsetRegs (op : Alu) (w : Registers) (index base symbol : Nat) :=
  let upper := op.left index 32
  let t := put (put (put w 10 index) 10 upper) 10 (op.right upper 30)
  let t := put (put t 12 base) 12 (offsetRow op index base)
  put (put t 10 symbol) 11 (op.plus 0 17)

def OffsetCode (code : List Insn) (start : Nat) : Prop :=
  ∀ op w, runSegment code op 8 (start+958) w =
    .read 8 (op.plus (w 2) 80) fun index =>
    .read 8 (op.plus (w 2) 56) fun base =>
    .read 1 (op.plus (offsetRow op index base) 2) fun symbol =>
      let r := offsetRegs op w index base symbol
      if op.plus 0 17 < symbol then .tail (address (start+502)) r
      else .tail (address (start+966)) r

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {fuel start index work : Nat}

private theorem offsetRow_eq (small : index < 256) (fits : work+3072 < 2^64) :
    offsetRow rv index (work+2048) = work+2048+4 * index := by
  change add _ (slli index 32 >>> 30) = _
  rw [add,slli,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
  omega

theorem OffsetCode.run (code : OffsetCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+958) w m)
    (stack : w 2+88 < 2^64) (state : Mapped domain 8 (w 2+80))
    (idx : readLE m 8 (w 2+80) = index) (slot : Mapped domain 8 (w 2+56))
    (ptr : readLE m 8 (w 2+56) = work+2048) (small : index < 256)
    (fits : work+3072 < 2^64) (table : Mapped domain 1024 (work+2048)) :
    ∃ r, r 10 = readLE m 1 (work+2048+4 * index+2) ∧ r 11 = 17 ∧ r 12 = work+2048+4 * index ∧
      (∀ i, i ∉ [10,11,12] → r i = w i) ∧
      Link.AtPC text domain s (fuel+8) (if 17 < r 10 then start+502 else start+966) r m := by
  let x := readLE m 1 (work+2048+4 * index+2)
  have row := offsetRow_eq small fits
  refine ⟨offsetRegs rv w index (work+2048) x,rfl,rfl,row,?_,?_⟩
  · intro i free
    simp at free
    simp only [offsetRegs,put,free,↓reduceIte]
  apply hit.then_segment image (by decide)
  rw [code rv w,show rv.plus (w 2) 80 = w 2+80 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (w 2) 56 = w 2+56 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load state idx (Link.Reaches.load slot ptr ?_)
  have addr : rv.plus (offsetRow rv index (work+2048)) 2 = work+2048+4 * index+2 := by
    rw [row]
    exact Nat.mod_eq_of_lt (by omega)
  rw [addr]
  refine Link.Reaches.load (fun i lo hi => table i (by omega) (by omega))
    (show readLE m 1 _ = x from rfl) ?_
  dsimp only
  rw [show offsetRegs rv w index (work+2048) x 10 = x from rfl,
    show rv.plus 0 17 = 17 from rfl]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
