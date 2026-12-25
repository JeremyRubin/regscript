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
  let neg := op.subWord 0 (w 22)
  let bits := op.mask neg 3
  let x := op.leftWord (w 21) bits
  let n := op.leftWord (w 18) bits
  let t := put (put (put w 10 neg) 11 size) 10 bits
  let t := put (put (put t 23 x) 24 n) 12 (op.plus x n)
  put (put t 11 (op.left size 3)) 10 (op.plus 0 0)

def padding (op : Alu) (w : Registers) :=
  let rounded := op.plus (w 24) 7
  let bytes := op.right rounded 3
  put (put (put w 10 rounded) 10 bytes) 20 (op.minus (w 19) bytes)

end RangeCode

open RangeCode in
structure RangeCode (code : List Insn) (slice : Nat) : Prop where
  source : ∀ w, runSegment code rv 1 (slice+157) w =
    if w 10 = 0 then .tail (address (slice+141)) w else .tail (address (slice+158)) w
  input : ∀ op w, runSegment code op 9 (slice+158) w =
    .read 8 (op.plus (w 2) 264) fun size =>
      let t := bitRange op w size
      if t 11 < t 12 then .tail (address (slice+141)) t else .tail (address (slice+167)) t
  output : ∀ op w, runSegment code op 2 (slice+167) w =
    let t := put w 11 (op.leftWord (w 20) 3)
    if t 11 < t 24 then .tail (address (slice+141)) t else .tail (address (slice+169)) t
  pad : ∀ op w, runSegment code op 3 (slice+169) w =
    .tail (address (slice+172)) (padding op w)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
