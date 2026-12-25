import ExecHashPathNodeCode
import ExecPolicyVerifyCharge
import WalkExecAllHashCounters
import RegScript.Compute

/-! PATH saves the exact logical block count for the activity report.
  The packed cost charges every step at the parent rate. The nonzero
  pool pointer selects that rule before the balance check. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

def pathMeasure (op : Alu) (w : Registers) (pre pool : Nat) :=
  let width := op.plus (w 21) 1
  let leaf := op.right (w 22) 7
  let pair := op.plus (w 18) width
  let extra := op.left pair 1
  let total := op.plus pre extra
  let pad := op.plus total 72
  let blocks := op.right pad 6
  let short := op.minus pad (w 18)
  let inner := op.mul blocks (w 20)
  let leafBlocks := op.right short 6
  let outer := op.mul leafBlocks leaf
  let setup := op.plus (w 20) 9
  let units := op.right setup 3
  let t := put (put (put (put w 10 width) 11 leaf) 13 pre) 16 pool
  let t := put (put (put (put t 12 pair) 12 extra) 13 total) 14 pad
  let t := put (put (put (put t 12 blocks) 14 short) 15 inner) 14 leafBlocks
  let t := put (put (put t 14 outer) 14 (op.plus outer inner)) 15 setup
  put (put t 15 units) 15 (op.plus units 1)

def pathPrice (op : Alu) (w : Registers) :=
  let calls := op.plus (w 11) (w 20)
  let rate := op.plus (w 12) 1
  let work := op.mul rate calls
  let t := put (put w 16 calls) 12 rate
  put (put t 12 work) 12 (op.plus work (w 15))

structure PathFeeCode (code : List Insn) (start : Nat) : Prop where
  measure : ∀ op w, runSegment code op 18 (start+284) w =
    .read 8 (op.plus (w 2) 1200) fun pre =>
    .read 8 (op.plus (w 9) 352) fun pool =>
      let t := pathMeasure op w pre pool
      if pool = 0 then .tail (address (start+346)) t else .tail (address (start+302)) t
  price : ∀ op w, runSegment code op 5 (start+302) w =
    .tail (address (start+349)) (pathPrice op w)
  cap : ∀ op w, runSegment code op 2 (start+349) w =
    let t := put w 15 (op.plus 0 1024)
    if t 15 < w 13 then .tail (address (start+353)) t else .tail (address (start+351)) t
  balance : ∀ op w, runSegment code op 2 (start+351) w =
    .read 4 (op.plus (w 9) 20) fun left =>
      let t := put w 13 left
      if left ≥ w 12 then .tail (address (start+389)) t else .tail (address (start+353)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
