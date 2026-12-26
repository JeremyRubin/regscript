import Link.Image

/-! Each of the first two cursor lengths is stored alongside
    the load of the next jump-table entry. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

def jumpReg (second : Bool) := if second then 12 else 16
def jumpSlot (second : Bool) := if second then 128 else 112
def jumpPos (second : Bool) := if second then 4 else 2
def jumpPC (second : Bool) := if second then 776 else 450
def roomReg (second : Bool) := if second then 15 else 5
def bitReg (second : Bool) := if second then 5 else 6

def readJump (op : Alu) (t : Registers) (second : Bool) (hi lo : Nat) :=
  let r := put (put t 7 hi) (if second then 12 else 28) lo
  let r := put (put r (bitReg second) (op.plus (t 6) (t (if second then 5 else 16)))) 7
    (op.left hi 8)
  put r (jumpReg second) (op.join (r 7) lo)

structure JumpCode (code : List Insn) (start : Nat) (second : Bool) : Prop where
  read : ∀ op t, runSegment code op 7 (start+jumpPC second) t =
    .read 1 (op.plus (t 12) (jumpPos second+1)) fun hi =>
    .read 1 (op.plus (t 12) (jumpPos second)) fun lo =>
      let r := readJump op t second hi lo
      .write 4 (op.plus (t 2) (jumpSlot second+8)) (op.low (r (bitReg second)))
        (if t (roomReg second) < r (jumpReg second) then .tail (address (start+502)) r
          else .tail (address (start+jumpPC second+7)) r)
  check : ∀ op r, runSegment code op 1 (start+jumpPC second+7) r =
    if r (jumpReg second) = 0 then .tail (address (start+502)) r
    else .tail (address (start+jumpPC second+8)) r

structure EndCode (code : List Insn) (start : Nat) : Prop where
  third : ∀ op t, runSegment code op 3 (start+886) t =
    let r := put t 17 (op.plus (t 5) (t 17))
    .write 4 (op.plus (t 2) 152) (op.low (r 17))
      (if t 15 = t 12 then .tail (address (start+502)) r else .tail (address (start+889)) r)
  last : ∀ op t, runSegment code op 5 (start+1472) t =
    let r := put (put t 12 (op.addWord (t 15) (t 12))) 15 (op.left (t 11) 1)
    let r := put r 11 (op.addWord (r 15) (t 11))
    .write 4 (op.plus (t 2) 168) (op.low (r 12))
      (if r 11 ≥ t 8 then .tail (address (start+1478)) r else .tail (address (start+1477)) r)
  nonempty : ∀ op t, runSegment code op 1 (start+1477) t =
    .tail (address (start+130)) t
  check : ∀ op t, runSegment code op 1 (start+1478) t =
    if t 12 ≠ 0 then .tail (address (start+502)) t else .tail (address (start+1479)) t
  empty : ∀ op t, runSegment code op 1 (start+1479) t =
    .tail (address (start+130)) t


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
