import ExecSegmentChargeCode

/-! The selector loop reads a signed byte, then zero-extends a second
  copy for the bank count or source call. The signed comparison with
  -65 selects the plural range 0x80 through 0xbf. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def readTag (op : Alu) (w : Registers) (ptr b : Nat) :=
  let t := put (put w 11 ptr) 12 (op.plus (w 10) 1)
  let t := put (put t 10 (op.plus ptr (w 10))) 10 (op.signed 8 b)
  put t 11 (op.mask (op.signed 8 b) 255)

structure SelectCode (code : List Insn) (start : Nat) : Prop where
  step : ∀ op w, runSegment code op 2 (start+38) w =
    let t := put w 22 (op.addWord (w 22) 1)
    if t 22 = w 18 then .tail (address (start+120)) t else .tail (address (start+40)) t
  check : ∀ op w, runSegment code op 3 (start+40) w =
    .read 8 (op.plus (w 20) 8) fun len =>
    .read 8 (op.plus (w 20) 16) fun pos =>
      let t := put (put w 11 len) 10 pos
      if pos = len then .tail (address (start+127)) t else .tail (address (start+43)) t
  select : ∀ op w, runSegment code op 7 (start+43) w =
    .read 8 (op.plus (w 20) 0) fun ptr =>
    .write 8 (op.plus (w 20) 16) (op.plus (w 10) 1) <|
    .read 1 (op.plus (op.plus ptr (w 10)) 0) fun b =>
      let t := readTag op w ptr b
      if op.signedKey (w 25) < op.signedKey (t 10) then .tail (address (start+110)) t
      else .tail (address (start+50)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
