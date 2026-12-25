import ExecPolicyByteBinaryCode

/-! The index checks precede each byte load. Once an input is
  exhausted the machine still increments its address, so the
  address is constrained only while the input remains live. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc policy fuel i j k : Nat} {xs ys : Bytes} {kind : Kind}

private theorem BinaryCode.leftByte (code : BinaryCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+718) w m)
    (index : w 12 = k) (size : w 11 = xs.length)
    (ptr : k < xs.length → w 14 = i+k) (value : SourceOp.Borrow domain m i xs) :
    Link.AtPC text domain s (fuel+3) (if w 12 < w 10 then policy+726 else policy+721)
      (put w 7 (xs[k]?.getD 0).toNat) m := by
  have test := code.testLeft w
  by_cases live : k < xs.length
  · rw [if_neg (show ¬w 12 ≥ w 11 by omega)] at test
    have room := value.room
    have byte := List.getElem?_eq_getElem live
    rw [byte, Option.getD_some]
    apply (hit.then_tail image (by decide) test).then_segment image (k := 2) (by decide)
    rw [code.left, ptr live, show rv.plus (i+k) 0 = i+k from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun p lo hi => value.mapped p (by omega) (by omega))
      (value.bytes k _ byte) ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  rw [if_pos (show w 12 ≥ w 11 by omega)] at test
  rw [List.getElem?_eq_none (by omega : xs.length ≤ k)]
  have skip := code.padLeft rv w
  by_cases right : w 12 < w 10
  · rw [if_pos right]
    rw [if_neg (Nat.not_le_of_lt right)] at skip
    exact (hit.then_tail image (by decide) test).then_tail image (by decide) skip
  rw [if_neg right]
  rw [if_pos (Nat.le_of_not_lt right)] at skip
  exact (hit.then_tail image (by decide) test).then_tail image (by decide) skip

private theorem BinaryCode.rightByte (code : BinaryCode (loadLinked text 0) policy)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if w 12 < w 10 then policy+726 else policy+721) w m)
    (index : w 12 = k) (size : w 10 = ys.length)
    (ptr : k < ys.length → w 15 = j+k) (value : SourceOp.Borrow domain m j ys) :
    ∃ n, Link.AtPC text domain s n (if w 18 = w 17 then policy+710 else policy+728)
      (put w 28 (ys[k]?.getD 0).toNat) m := by
  by_cases live : k < ys.length
  · rw [if_pos (show w 12 < w 10 by omega)] at hit
    have room := value.room
    have byte := List.getElem?_eq_getElem live
    rw [byte, Option.getD_some]
    refine ⟨fuel+2, hit.then_segment image (by decide) ?_⟩
    rw [code.right, ptr live, show rv.plus (j+k) 0 = j+k from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun p lo hi => value.mapped p (by omega) (by omega))
      (value.bytes k _ byte) ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  rw [if_neg (show ¬w 12 < w 10 by omega)] at hit
  rw [List.getElem?_eq_none (by omega : ys.length ≤ k)]
  have skip := code.padRight rv w
  simp only [ne_eq, ite_not] at skip
  by_cases same : w 18 = w 17
  · rw [if_pos same] at skip ⊢
    exact ⟨_, (hit.then_tail image (by decide) skip).then_tail image (by decide) (code.toJoin _)⟩
  rw [if_neg same] at skip ⊢
  exact ⟨_, hit.then_tail image (by decide) skip⟩

private theorem BinaryCode.combine {x y : UInt8} (code : BinaryCode (loadLinked text 0) policy)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if w 18 = w 17 then policy+710 else policy+728) w m)
    (op : w 18 = kind.code.toNat) (binary : kind.binary = true)
    (maskTag : w 5 = 38) (joinTag : w 17 = 39)
    (left : w 7 = x.toNat) (right : w 28 = y.toNat) :
    ∃ n, Link.AtPC text domain s n (policy+711)
      (put w 7 (byteAt kind.code x y).toNat) m := by
  rw [op, joinTag] at hit
  have test := code.testMask w
  rw [op, maskTag] at test
  cases kind with
  | invert | reverse => contradiction
  | or =>
    rw [if_pos (by decide)] at hit
    have value := code.join rv w
    rw [left, right, show rv.join y.toNat x.toNat = (x ||| y).toNat by
      rw [UInt8.toNat_or]; exact Nat.or_comm _ _] at value
    exact ⟨_, hit.then_tail image (by decide) value⟩
  | and =>
    rw [if_neg (by decide)] at hit test
    have value := code.mask rv w
    rw [left, right, show rv.mask y.toNat x.toNat = (x &&& y).toNat by
      rw [UInt8.toNat_and]; exact Nat.and_comm _ _] at value
    exact ⟨_, (hit.then_tail image (by decide) test).then_tail image (by decide) value⟩
  | xor =>
    rw [if_neg (by decide)] at hit
    rw [if_pos (by decide)] at test
    have value := code.xor rv w
    rw [left, right, show rv.xor y.toNat x.toNat = (x ^^^ y).toNat by
      rw [UInt8.toNat_xor]; exact Nat.xor_comm _ _] at value
    exact ⟨_, (hit.then_tail image (by decide) test).then_tail image (by decide) value⟩

def binaryBytes (w : Registers) (x y out : UInt8) :=
  put (put (put w 7 x.toNat) 28 y.toNat) 7 out.toNat

theorem BinaryCode.byte (code : BinaryCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+718) w m)
    (op : w 18 = kind.code.toNat) (binary : kind.binary = true)
    (maskTag : w 5 = 38) (joinTag : w 17 = 39) (index : w 12 = k)
    (left : w 11 = xs.length) (right : w 10 = ys.length)
    (first : k < xs.length → w 14 = i+k) (second : k < ys.length → w 15 = j+k)
    (x : SourceOp.Borrow domain m i xs) (y : SourceOp.Borrow domain m j ys) :
    let a := xs[k]?.getD 0
    let b := ys[k]?.getD 0
    ∃ n, Link.AtPC text domain s n (policy+711)
      (binaryBytes w a b (byteAt kind.code a b)) m := by
  have loaded := code.leftByte image hit index left first x
  let t := put w 7 (xs[k]?.getD 0).toNat
  obtain ⟨_, read⟩ := code.rightByte (w := t) image loaded index right second y
  exact code.combine (w := put t 28 (ys[k]?.getD 0).toNat)
    (x := xs[k]?.getD 0) (y := ys[k]?.getD 0) image read op binary maskTag joinTag rfl rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
