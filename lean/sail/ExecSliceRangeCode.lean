import ExecSliceChargeCode

/-! The packed scalar path converts start and length to bits, checks
  both the source and the destination, then rounds up for padding. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseSliceFields

def scale (f : Fields) := if f.bytes then 8 else 1

namespace RangeCode

def bitRange (op : Alu) (w : Registers) (size : Nat) :=
  let neg := op.subWord 0 (w 23)
  let bits := op.mask neg 3
  let x := op.leftWord (w 22) bits
  let n := op.leftWord (w 20) bits
  let t := put (put (put w 10 neg) 11 size) 10 bits
  let top := op.left (op.plus x n) 32
  let t := put (put (put t 21 x) 25 n) 10 (op.plus x n)
  let t := put (put t 10 top) 12 (op.right top 32)
  put (put t 11 (op.left size 3)) 10 (op.plus 0 0)

def padding (op : Alu) (w : Registers) :=
  let rounded := op.plus (w 25) 7
  let bytes := op.right rounded 3
  put (put (put w 10 rounded) 10 bytes) 19 (op.minus (w 18) bytes)

end RangeCode

open RangeCode in
structure RangeCode (code : List Insn) (slice : Nat) : Prop where
  source : ∀ w, runSegment code rv 1 (slice+240) w =
    if w 10 = 0 then .tail (address (slice+223)) w else .tail (address (slice+241)) w
  input : ∀ op w, runSegment code op 11 (slice+241) w =
    .read 8 (op.plus (w 2) 272) fun size =>
      let t := bitRange op w size
      if t 11 < t 12 then .tail (address (slice+223)) t else .tail (address (slice+252)) t
  output : ∀ op w, runSegment code op 2 (slice+252) w =
    let t := put w 11 (op.leftWord (w 24) 3)
    if t 11 < t 25 then .tail (address (slice+223)) t else .tail (address (slice+254)) t
  pad : ∀ op w, runSegment code op 3 (slice+254) w =
    .tail (address (slice+257)) (padding op w)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
