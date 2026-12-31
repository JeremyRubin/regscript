import Link.Image
import Link.Effects

/-! The decoder sums both extra-bit widths and the offset code before
    it attempts to consume any of these fields. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def lengthWidthsRegs (op : Alu) (w : Registers) (ml ll : Nat) :=
  let mt := op.plus 0x1c000 (2^64-0x36c)
  let lt := op.plus 0x1c000 (2^64-0x2a4)
  let v := put (put (put (put w 17 0x1c000) 17 mt) 17 (op.plus mt (w 16))) 17 ml
  let v := put (put (put (put v 5 0x1c000) 5 lt) 5 (op.plus lt (w 13))) 6 ll
  let subtotal := op.plus ml (w 10)
  put (put v 7 subtotal) 7 (op.plus subtotal ll)

def LengthWidthsCode (code : List Insn) (start : Nat) : Prop :=
  ∀ op w, runSegment code op 11 (start+1021) w =
    let mt := op.plus 0x1c000 (2^64-0x36c)
    let lt := op.plus 0x1c000 (2^64-0x2a4)
    .read 1 (op.plus (op.plus mt (w 16)) 0) fun ml =>
    .read 1 (op.plus (op.plus lt (w 13)) 0) fun ll =>
      let r := lengthWidthsRegs op w ml ll
      if w 31 < r 7 then .tail (address (start+502)) r else .tail (address (start+1032)) r

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {fuel start ll ml : Nat}

theorem LengthWidthsCode.run (code : LengthWidthsCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+1021) w m)
    (lit : w 13 < 36) (matchLen : w 16 < 53) (offset : w 10 ≤ 17)
    (llByte : Mapped domain 1 (0x1bd5c+w 13)) (llRead : readLE m 1 (0x1bd5c+w 13) = ll)
    (mlByte : Mapped domain 1 (0x1bc94+w 16)) (mlRead : readLE m 1 (0x1bc94+w 16) = ml) :
    ∃ r, r 5 = 0x1bd5c+w 13 ∧ r 6 = ll ∧ r 7 = ml+w 10+ll ∧ r 17 = ml ∧
      (∀ i, i ∉ [5,6,7,17] → r i = w i) ∧
      Link.AtPC text domain s (fuel+11) (if w 31 < r 7 then start+502 else start+1032) r m := by
  have mt : rv.plus (rv.plus 0x1c000 (2^64-0x36c)) (w 16) = 0x1bc94+w 16 := by
    rw [show rv.plus 0x1c000 (2^64-0x36c) = 0x1bc94 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have lt : rv.plus (rv.plus 0x1c000 (2^64-0x2a4)) (w 13) = 0x1bd5c+w 13 := by
    rw [show rv.plus 0x1c000 (2^64-0x2a4) = 0x1bd5c from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨lengthWidthsRegs rv w ml ll,lt,rfl,?_,rfl,?_,?_⟩
  · have : ml < 256 := mlRead ▸ read_fits m 1 _
    have : ll < 256 := llRead ▸ read_fits m 1 _
    change add (add ml (w 10)) ll = _
    unfold add
    omega
  · intro i free
    simp at free
    simp only [lengthWidthsRegs,put,free,↓reduceIte]
  apply hit.then_segment image (by decide)
  rw [code rv w]
  dsimp only
  rw [mt,lt,show rv.plus (0x1bc94+w 16) 0 = 0x1bc94+w 16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (0x1bd5c+w 13) 0 = 0x1bd5c+w 13 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load mlByte mlRead (Link.Reaches.load llByte llRead ?_)
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
