import ExecHashPathNodeCode
import ExecPolicyVerifyCharge
import ExecHashCounters
import RegScript.Compute

/-! PATH bounds the full two-child preimage before charging the
  parent rate for all levels and the optional leaf. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

def pathMeasure (op : Alu) (w : Registers) (pre : Nat) :=
  let width := op.plus (w 22) 1
  let pair := op.plus (w 18) width
  let extra := op.left pair 1
  let t := put (put (put w 10 (op.plus (w 21) 0)) 11 pre) 21 (op.plus (w 22) 0)
  let t := put (put t 22 width) 12 pair
  put (put t 12 extra) 11 (op.plus pre extra)

def pathPrice (op : Alu) (w : Registers) :=
  let leaf := op.right (w 10) 7
  let pad := op.plus (w 11) 72
  let setup := op.plus (w 20) 9
  let blocks := op.right pad 6
  let t := put (put (put w 13 leaf) 12 pad) 11 setup
  let t := put (put t 15 blocks) 12 (op.right setup 3)
  put (put t 14 (op.plus leaf (w 20))) 13 (op.plus blocks 1)

def pathBalance (op : Alu) (w : Registers) (left : Nat) :=
  let work := op.mul (w 13) (w 14)
  let fee := op.plus (w 12) work
  let t := put (put w 11 left) 13 work
  put (put t 12 fee) 12 (op.plus fee 1)

structure PathFeeCode (code : List Insn) (start : Nat) : Prop where
  measure : ∀ op w, runSegment code op 7 (start+375) w =
    .read 8 (op.plus (w 2) 1232) fun pre =>
      .tail (address (start+382)) (pathMeasure op w pre)
  cap : ∀ op w, runSegment code op 2 (start+382) w =
    let t := put w 12 (op.plus 0 1024)
    if t 12 < w 11 then .tail (address (start+400)) t else .tail (address (start+384)) t
  price : ∀ op w, runSegment code op 10 (start+384) w =
    (.write 8 (op.plus (w 2) 32) (op.plus (w 11) 72) <|
    .write 8 (op.plus (w 2) 48) (op.right (w 10) 7) <|
    .write 8 (op.plus (w 2) 24) (op.right (op.plus (w 11) 72) 6) <|
    .tail (address (start+394)) (pathPrice op w))
  balance : ∀ op w, runSegment code op 6 (start+394) w =
    .read 4 (op.plus (w 9) 20) fun left =>
    .write 8 (op.plus (w 2) 40) (w 14) <|
      let t := pathBalance op w left
      if left ≥ t 12 then .tail (address (start+429)) t else .tail (address (start+400)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
