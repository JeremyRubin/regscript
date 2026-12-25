import ExecPolicyByteBinaryLoop
import ExecPolicyBytePrefix

/-! One pass appends the corresponding byte of the padded output.
  The countdown branch chooses the next read or the writer. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc policy fuel i j k : Nat} {xs ys : Bytes} {kind : Kind}

private theorem BinaryCode.emit {b : UInt8} {dest left : Nat}
    (code : BinaryCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+711) w a)
    (ptr : w 16 = dest) (room : dest < 2^64) (byte : w 7 = b.toNat)
    (count : binaryNext rv w 6 = left) :
    Link.AtPC text domain s (fuel+7) (if left = 0 then policy+733 else policy+718)
      (binaryNext rv w) (storeLE a 1 dest b.toNat) := by
  apply hit.then_segment image (by decide)
  rw [code.write, ptr, byte, show rv.plus dest 0 = dest from Nat.mod_eq_of_lt room]
  refine Link.Reaches.store (show rv.byte b.toNat = b.toNat from Nat.mod_eq_of_lt b.toNat_lt) ?_
  dsimp only
  rw [count]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem BinaryCode.step (code : BinaryCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+718) w a)
    (loop : BinaryLoop domain v w pc m i j xs ys k)
    (pre : Prefix v m a (kind.output xs ys) k)
    (op : v 12 = kind.code.toNat) (binary : kind.binary = true)
    (live : k < max xs.length ys.length) :
    ∃ n t z, BinaryLoop domain v t pc m i j xs ys (k+1) ∧
      Prefix v m z (kind.output xs ys) (k+1) ∧
      Link.AtPC text domain s n
        (if max xs.length ys.length - (k+1) = 0 then policy+733 else policy+718) t z := by
  let x := xs[k]?.getD 0
  let y := ys[k]?.getD 0
  let b := byteAt kind.code x y
  have expected : (kind.output xs ys)[k]? = some b := by
    have direct : kind ≠ .reverse := by rintro rfl; contradiction
    rw [output_byte kind xs ys k (by rwa [output_length, if_pos binary]), if_neg direct]
  obtain ⟨_, read⟩ := code.byte image hit (loop.kind.trans op) binary loop.maskTag loop.joinTag
    loop.index loop.leftSize loop.rightSize loop.leftPtr loop.rightPtr
    (pre.keep loop.first.value loop.leftSafe) (pre.keep loop.second.value loop.rightSafe)
  have next := loop.next live x y b
  have := loop.stack.top
  have := loop.stack.fits 2
  have small := Nat.lt_of_lt_of_le live loop.bound
  have written := code.emit (b := b) (w := binaryBytes w x y b) image read
    loop.writePtr (by omega) rfl next.count
  exact ⟨_, _, _, next, pre.step small expected, written⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
