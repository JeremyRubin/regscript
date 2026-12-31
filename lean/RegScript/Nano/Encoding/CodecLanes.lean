import RegScript.Nano.Values.RowEncoding
import RegScript.Nano.Control.GateTransfer
import RegScript.Nano.Encoding.Packing

namespace RegScript.NanoBase.RowEncoding
open Std.Tactic.BVDecide ValueProgram CompiledMerkle

def packed (op : Op) (xs : Bytes) : Option Bytes := do
  match op with
  | .compact => guard (xs.length=8);return Packing.compact (Fields.unsigned xs.reverse).toUInt64
  | .pack fmt => guard (xs.length=8);Packing.pack fmt.code (Fields.unsigned xs.reverse).toUInt64
  | .unpack fmt => return Packing.word (← Packing.unpack fmt.code xs).toNat

theorem packed_eq (op : Op) (xs : Bytes) : packed op xs=result op xs := by
  cases op <;> simp only [packed,result,Packing.compact_eq,Packing.pack_eq,Packing.unpack_eq,Packing.word_eq,Fields.unsigned_eq]

theorem resultBound (op : Op) (xs ys : Bytes) (h : result op xs=some ys) : ys.length≤9 := by
  have lenWord (v : Nat) : (ReleaseWords.word v).length=8 := by simp [ReleaseWords.word,VM.bigEndian]
  cases op with
  | compact =>
    by_cases n : xs.length=8 <;> simp [result,n,guard,failure] at h
    subst ys;unfold ReleaseWords.compact
    split
    · simp
    · split
      · simp [VM.bigEndian]
      · split <;> simp [VM.bigEndian,ReleaseWords.word]
  | pack fmt =>
    by_cases n : xs.length=8 <;> simp [result,n,guard,failure] at h
    let value := (VM.unsigned xs.reverse).toUInt64
    have mag := RowWord.magLength value.toNat 8 value.toNat_lt
    cases fmt with
    | signed =>
      change some (VM.CPolicyEncode.encodeBits value)=some ys at h
      rw [←Option.some.inj h];unfold VM.CPolicyEncode.encodeBits
      split
      · simp
      · rw [←VM.CPolicyEncode.chunks_eq];exact RowWord.chunksLength _ 8 _ (VM.CPolicyEncode.magnitude value).toNat_lt
    | little => exact Nat.le_trans (Option.some.inj h ▸ mag) (by decide)
    | big =>
      change some (ReleaseWords.magnitudeLE value.toNat).reverse=some ys at h
      rw [←Option.some.inj h,List.length_reverse];omega
  | unpack fmt =>
    cases e : ReleaseWords.unpack fmt.code xs with
    | none => simp [result,e] at h
    | some w => simp [result,e] at h;rw [←h,lenWord];decide

def serialized : Option Bytes → Frame Width
  | none => fun _ => false
  | some xs => fun i => if i.val=0 then true else BankProgram.encodeValue 520 xs i

private def index (i : Fin Width) := i.val-11
private def lane (i : Fin Width) : Fin 520 := ⟨index i/8,by have h := i.isLt;change i.val<4171 at h;unfold index;omega⟩
private def pin (i : Fin Width) : Fin 8 := ⟨index i%8,by omega⟩

def encodePin (e : Row) (i : Fin Width) : BVLogicalExpr :=
  let present := GateTransfer.bit e ⟨0,by decide⟩
  if i.val=0 then present else .gate .and present
    (if j : i.val≤10 then GateTransfer.bit (length e) ⟨i.val-1,by omega⟩
    else GateTransfer.bit (ValueBytes.get e (lane i)) (pin i))

theorem encodePin_eq (e : Row) (i : Fin Width) (a : BVExpr.Assignment) :
    (encodePin e i).eval a=serialized (observe (e.eval a)) i := by
  have gate (p q : BVLogicalExpr) : BVLogicalExpr.eval a (.gate .and p q)=(p.eval a && q.eval a) := rfl
  by_cases z : i.val=0
  · cases h : (e.eval a).getLsbD 0 <;> simp [encodePin,z,GateTransfer.bit_eq,observe,serialized,h]
  · simp only [encodePin,z,if_false,gate,GateTransfer.bit_eq]
    cases h : (e.eval a).getLsbD 0 with
    | false => simp [observe,h,serialized]
    | true =>
      simp only [observe,h,if_true,serialized,z,if_false,Bool.true_and,BankProgram.encodeValue]
      by_cases j : i.val≤10
      · simp only [j,dif_pos,if_true,GateTransfer.bit_eq,length_read];rfl
      · simp only [dif_neg j,if_neg j,GateTransfer.bit_eq]
        exact congrArg (fun b : UInt8 => b.toNat.testBit (pin i).val) (ValueBytes.get_eq e (lane i) a)

theorem serialized_value (v : Bytes) (fit : v.length≤520) :
    serialized (some v)=BankProgram.encodeValue 520 v := by
  funext i
  by_cases z : i.val=0 <;> simp [serialized,z,BankProgram.encodeValue,fit]

theorem serialized_eq (xs : Option Bytes) (bound : ∀ v,xs=some v → v.length≤520) :
    observe (CandidateProbe.bits (serialized xs))=xs := by
  have low := CandidateProbe.bits_at (serialized xs) (⟨0,by decide⟩ : Fin Width)
  cases xs with
  | none => simp only [observe,low];rfl
  | some v =>
    have fit := bound v rfl
    rw [observe,low,show serialized (some v) ⟨0,by decide⟩=true from rfl,if_pos rfl,serialized_value v fit]
    exact congrArg some (read_bank v fit)

end RegScript.NanoBase.RowEncoding
