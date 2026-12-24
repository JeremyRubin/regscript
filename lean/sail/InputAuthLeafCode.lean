import InputAuthCode

/-! Verify_input bounds the control length and reads the tag at the
  beginning of the control span. Two tests implement the leaf bitmap. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def controlBound (op : Alu) (w : Registers) :=
  put (put (put w 13 4096) 13 (op.plus 4096 1)) 17 (op.plus 0 0)

def controlMask (op : Alu) (w : Registers) :=
  put (put w 13 (op.mask (w 14) 31)) 29 (op.plus 0 1)

def tagIndex (op : Alu) (w : Registers) (b : Nat) :=
  let t := put (put w 9 b) 13 (op.plus b (2^64-0xdb))
  put (put t 29 (op.plus 0 28)) 17 (op.plus 0 0)

def tagBitmap (op : Alu) (w : Registers) :=
  let t := put (put w 29 0x10004000) 29 (op.plus 0x10004000 1)
  let t := put t 13 (op.right (t 29) (w 13 % 64))
  put t 13 (op.mask (t 13) 1)

structure AuthLeafCode (code : List Insn) (start : Nat) : Prop where
  bound : ∀ op w, runSegment code op 4 (start+110) w =
    let t := controlBound op w
    if t 13 < w 14 then .tail (address (start+262)) t else .tail (address (start+114)) t
  mask : ∀ op w, runSegment code op 3 (start+114) w =
    let t := controlMask op w
    if t 13 ≠ t 29 then .tail (address (start+262)) t else .tail (address (start+117)) t
  index : ∀ op w, runSegment code op 5 (start+117) w =
    .read 1 (op.plus (w 6) 0) fun b =>
    let t := tagIndex op w b
    if t 29 < t 13 then .tail (address (start+262)) t else .tail (address (start+122)) t
  bitmap : ∀ op w, runSegment code op 5 (start+122) w =
    let t := tagBitmap op w
    if t 13 = 0 then .tail (address (start+262)) t else .tail (address (start+127)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
