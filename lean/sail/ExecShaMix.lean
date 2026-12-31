import ExecShaSchedule
import ExecShaUpdateCode

/-! The register allocation rotates eight working words per iteration.
  The result agrees with the reference on all inputs, including registers
  whose upper 32 bits are stale. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

open Extensions.StreamingSha

private theorem rotate (x : UInt32) (n : UInt32) :
    (x <<< (32-n)) ||| (x >>> n) = ops.rotate x n := UInt32.or_comm _ _

private theorem sum4 (a b lo hi : UInt32) : b+a+lo+hi = hi+b+(lo+a) := by ac_rfl

theorem expandWord_eq (prev : Nat) (b x y : UInt32) :
    rv.low (expandWord rv prev b.toNat y.toNat x.toNat) =
      (nextWord (word prev) b x y).toNat := by
  rw [word.low, expandWord]
  simp (disch := decide) only [word.plus, word.xor, word.join, word.shift, word.left,
    word.right, word.signed, word.ofWord]
  rw [show word 15 = 32 - word 17 from rfl, show word 13 = 32 - word 19 from rfl,
    show word 25 = 32 - word 7 from rfl, show word 14 = 32 - word 18 from rfl,
    rotate, rotate, rotate, rotate]
  exact congrArg UInt32.toNat (sum4 _ _ _ _)

def lanes (w : Registers) : Words :=
  ⟨word (w 5), word (w 20), word (w 16), word (w 30),
   word (w 14), word (w 13), word (w 12), word (w 31)⟩

def sigmaA (op : Alu) (a : Nat) :=
  let x := op.plus a 0
  let r2 := op.join (op.left x 30) (op.shift x 2)
  let r13 := op.join (op.left x 19) (op.shift x 13)
  let r22 := op.join (op.left x 10) (op.shift x 22)
  op.xor (op.xor r2 r13) r22

def sigmaE (op : Alu) (e : Nat) :=
  let x := op.plus e 0
  let r6 := op.join (op.left x 26) (op.shift e 6)
  let r11 := op.join (op.left x 21) (op.shift x 11)
  let r25 := op.join (op.left x 7) (op.shift x 25)
  op.xor (op.xor r6 r11) r25

def temp1 (op : Alu) (w : Registers) (k msg : Nat) :=
  let e := op.plus (w 14) 0
  let f := op.plus (w 13) 0
  let g := op.plus (w 12) 0
  let ch := op.xor (op.mask (op.xor f g) e) g
  let kw := op.plus (op.signed 32 k) (op.signed 32 msg)
  op.plus (op.plus (op.plus ch (w 31)) (sigmaE op (w 14))) kw

def temp2 (op : Alu) (w : Registers) :=
  let a := op.plus (w 5) 0
  let maj := op.xor (op.mask (op.xor (w 20) (w 16)) a) (op.mask (w 20) (w 16))
  op.plus (sigmaA op (w 5)) maj

private theorem sigmaA_eq (a : Nat) : word (sigmaA rv a) =
    ops.xor (ops.xor (ops.rotate (word a) 2) (ops.rotate (word a) 13))
      (ops.rotate (word a) 22) := by
  simp (disch := decide) only [sigmaA, word.xor, word.join, word.shift, word.left, word.plus,
    word.zero, UInt32.add_zero]
  rw [show word 30 = 32 - word 2 from rfl, show word 19 = 32 - word 13 from rfl,
    show word 10 = 32 - word 22 from rfl, rotate, rotate, rotate]
  rfl

private theorem sigmaE_eq (e : Nat) : word (sigmaE rv e) =
    ops.xor (ops.xor (ops.rotate (word e) 6) (ops.rotate (word e) 11))
      (ops.rotate (word e) 25) := by
  simp (disch := decide) only [sigmaE, word.xor, word.join, word.shift, word.left, word.plus,
    word.zero, UInt32.add_zero]
  rw [show word 26 = 32 - word 6 from rfl, show word 21 = 32 - word 11 from rfl,
    show word 7 = 32 - word 25 from rfl, rotate, rotate, rotate]
  rfl

private theorem temp1_eq (w : Registers) (k msg : UInt32) :
    let s := lanes w
    word (temp1 rv w k.toNat msg.toNat) =
      s.h + ops.xor (ops.xor (ops.rotate s.e 6) (ops.rotate s.e 11)) (ops.rotate s.e 25)
       + Hash.nativeWords.choose s.e s.f s.g + (k + msg) := by
  simp only [temp1, word.plus, word.signed, word.xor, word.mask, word.ofWord, word.zero,
    UInt32.add_zero, word.choose, sigmaE_eq, lanes]
  ac_rfl

private theorem temp2_eq (w : Registers) :
    let s := lanes w
    word (temp2 rv w) =
      ops.xor (ops.xor (ops.rotate s.a 2) (ops.rotate s.a 13)) (ops.rotate s.a 22)
        + Hash.nativeWords.majority s.a s.b s.c := by
  simp only [temp2, word.plus, word.xor, word.mask, word.zero, UInt32.add_zero,
    word.majority, sigmaA_eq, lanes]

private theorem fields (op : Alu) (w : Registers) (k msg : Nat) :
    let r := roundRegs op w k msg
    let move := fun x => op.plus x 0
    r 5 = op.plus (temp2 op w) (temp1 op w k msg) ∧
    r 20 = move (move (w 5)) ∧ r 16 = move (w 20) ∧ r 30 = move (move (w 16)) ∧
    r 14 = op.plus (temp1 op w k msg) (w 30) ∧
    r 13 = move (move (w 14)) ∧ r 12 = move (move (w 13)) ∧ r 31 = move (move (w 12)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem round_eq (w : Registers) (k msg : UInt32) :
    lanes (roundRegs rv w k.toNat msg.toNat) = mix (lanes w) k msg := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := fields rv w k.toNat msg.toNat
  rw [lanes, a, b, c, d, e, f, g, h]
  simp only [word.plus, word.zero, UInt32.add_zero]
  rw [UInt32.add_comm (word (temp2 rv w)), UInt32.add_comm (word (temp1 rv w k.toNat msg.toNat))
    (word (w 30)), temp1_eq, temp2_eq]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
