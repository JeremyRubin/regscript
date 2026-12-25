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
  step : ∀ op w, runSegment code op 2 (start+60) w =
    let t := put w 23 (op.addWord (w 23) 1)
    if t 23 = w 18 then .tail (address (start+216)) t else .tail (address (start+62)) t
  check : ∀ op w, runSegment code op 3 (start+62) w =
    .read 8 (op.plus (w 20) 8) fun len =>
    .read 8 (op.plus (w 20) 16) fun pos =>
      let t := put (put w 11 len) 10 pos
      if pos = len then .tail (address (start+23)) t else .tail (address (start+65)) t
  select : ∀ op w, runSegment code op 7 (start+65) w =
    .read 8 (op.plus (w 20) 0) fun ptr =>
    .write 8 (op.plus (w 20) 16) (op.plus (w 10) 1) <|
    .read 1 (op.plus (op.plus ptr (w 10)) 0) fun b =>
      let t := readTag op w ptr b
      if op.signedKey (w 26) < op.signedKey (t 10) then .tail (address (start+133)) t
      else .tail (address (start+72)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
