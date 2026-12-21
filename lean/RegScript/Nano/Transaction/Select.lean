import RegScript.Nano.Transaction.Fields
import RegScript.Nano.Operand.Route

namespace RegScript.NanoBase.TransactionFields
open CandidateProbe OperandFrame

def wordPin (s : Shape) (k : Key s) (j : Fin (width s k*8)) : Fin (total s*8) :=
  pin s k ⟨j.val/8,by have h := j.isLt; omega⟩ ⟨j.val%8,Nat.mod_lt _ (by decide)⟩

theorem word_bit (tx : Host.Tx) (idx : UInt32) (k : Key (shape tx)) (n : Nat)
    (serialized : data tx idx k = Host.le (width (shape tx) k) n) (j : Fin (width (shape tx) k*8)) :
    encode tx idx (wordPin (shape tx) k j)=n.testBit j.val := by
  let i : Fin (width (shape tx) k) := ⟨j.val/8,by have := j.isLt; omega⟩
  let b : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have read := pin_eq tx idx k i b
  have eq : (data tx idx k)[i.val]'(by rw [field_width]; exact i.isLt)=UInt8.ofNat (n >>> (8*i.val)) := by
    simp [serialized,Host.le]
  apply read.trans
  rw [eq]
  change (BitVec.ofNat 8 (n >>> (8*i.val))).getLsbD b.val=_
  rw [BitVec.getLsbD_ofNat,Nat.testBit_shiftRight]
  simp only [b.isLt,decide_true,Bool.true_and]
  congr 1
  dsimp [i,b]; omega

def chosen (s : Shape) : Route (total s*8) (Fin s.inputs.length) :=
  .index 32 (wordPin s .selected) s.inputs.length (fun i => if h : i<s.inputs.length then .send ⟨i,h⟩ else .reject)

/-- Execute the continuation for the input index carried in the original
transaction frame. An out-of-range uint32 index rejects at the selector. -/
def withInput (s : Shape) (raw : Layout (total s*8) n) (next : Fin s.inputs.length → Body n) : Body n :=
  (chosen s).body raw next

theorem selected_value (tx : Host.Tx) (idx : UInt32) :
    number (encode tx idx) (wordPin (shape tx) .selected)=idx.toNat :=
  number_of _ _ _ idx.toBitVec.isLt (word_bit tx idx .selected idx.toNat rfl)

theorem withInput_eq (tx : Host.Tx) (idx : UInt32) (raw : Layout (total (shape tx)*8) n)
    (next : Fin (shape tx).inputs.length → Body n) (f : Frame n) (input : raw.get f=encode tx idx) :
    run (withInput (shape tx) raw next) f =
      if h : idx.toNat<(shape tx).inputs.length then run (next ⟨idx.toNat,h⟩) f else none := by
  rw [withInput,Route.body_eq,input]
  let got := number (encode tx idx) (wordPin (shape tx) .selected)
  let bound := (shape tx).inputs.length
  let send := fun i => if h : i<bound then (Route.send ⟨i,h⟩ : Route (total (shape tx)*8) (Fin bound)) else .reject
  change ((if got<bound then (send got).eval (encode tx idx) else none).bind _) = _
  have same : got=idx.toNat := selected_value tx idx
  rw [same]
  unfold send bound
  by_cases live : idx.toNat<(shape tx).inputs.length
  · rw [if_pos live,dif_pos live,dif_pos live]; rfl
  · rw [if_neg live,dif_neg live]; rfl

end RegScript.NanoBase.TransactionFields
