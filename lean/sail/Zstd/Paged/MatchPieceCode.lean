import Link.Image

/-! A fragment stops at the earlier of the requested length, the
    destination boundary and the source boundary. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def positionRegs (op : Alu) (w : Registers) (base : Nat) :=
  let t := put (put w 12 base) 20 (op.plus (w 11) (w 20))
  let slot := op.leftWord (w 14) 11
  let v := put (put t 21 slot) 10 (op.plus base (w 10))
  put v 21 (op.plus (v 10) slot)

structure PieceCode (code : List Insn) (start : Nat) : Prop where
  dest : ∀ op w, runSegment code op 3 (start+103) w =
    let t := put (put w 10 (op.minus (w 27) (w 20))) 8 (op.plus (w 26) 0)
    if w 26 < t 10 then .tail (address (start+107)) t else .tail (address (start+106)) t
  destEnd : ∀ op w, runSegment code op 1 (start+106) w =
    .tail (address (start+107)) (put w 8 (op.plus (w 10) 0))
  src : ∀ op w, runSegment code op 3 (start+107) w =
    let off := op.mask (w 12) 2047
    let t := put (put w 10 off) 12 (op.minus (w 27) off)
    if w 8 < t 12 then .tail (address (start+111)) t else .tail (address (start+110)) t
  srcEnd : ∀ op w, runSegment code op 1 (start+110) w =
    .tail (address (start+111)) (put w 8 (op.plus (w 12) 0))
  pointers : ∀ op w, runSegment code op 5 (start+111) w =
    .read 8 (op.plus (w 18) 0) fun base =>
      .tail (address (start+116)) (positionRegs op w base)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
