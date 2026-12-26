import ExecHashPathNodeCode
import ExecPolicyVerifyCharge
import ExecHashCounters
import RegScript.Compute

/-! PATH bounds the full two-child preimage before charging the
  parent rate for all levels and the optional leaf. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

def pathMeasure (op : Alu) (w : Registers) (pre : Nat) :=
  let width := op.plus (w 21) 1
  let pair := op.plus (w 18) width
  let extra := op.left pair 1
  let t := put (put (put w 12 pre) 10 width) 11 pair
  put (put t 11 extra) 12 (op.plus pre extra)

def pathPrice (op : Alu) (w : Registers) :=
  let leaf := op.right (w 22) 7
  let pad := op.plus (w 12) 72
  let setup := op.plus (w 20) 9
  let blocks := op.right pad 6
  let t := put (put (put w 11 leaf) 13 pad) 12 setup
  let t := put (put t 14 blocks) 12 (op.right setup 3)
  put (put t 15 (op.plus leaf (w 20))) 17 (op.plus blocks 1)

def pathBalance (op : Alu) (w : Registers) (left : Nat) :=
  let work := op.mul (w 17) (w 15)
  let fee := op.plus (w 12) work
  let t := put (put w 16 left) 17 work
  put (put t 12 fee) 12 (op.plus fee 1)

structure PathFeeCode (code : List Insn) (start : Nat) : Prop where
  measure : ∀ op w, runSegment code op 5 (start+268) w =
    .read 8 (op.plus (w 2) 1216) fun pre =>
      .tail (address (start+273)) (pathMeasure op w pre)
  cap : ∀ op w, runSegment code op 2 (start+273) w =
    let t := put w 11 (op.plus 0 1024)
    if t 11 < w 12 then .tail (address (start+287)) t else .tail (address (start+275)) t
  price : ∀ op w, runSegment code op 7 (start+275) w =
    .tail (address (start+282)) (pathPrice op w)
  balance : ∀ op w, runSegment code op 5 (start+282) w =
    .read 4 (op.plus (w 9) 20) fun left =>
      let t := pathBalance op w left
      if left ≥ t 12 then .tail (address (start+337)) t else .tail (address (start+287)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
