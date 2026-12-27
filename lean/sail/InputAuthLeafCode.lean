import InputAuthCode

/-! Verify_input bounds the control length and reads the tag at the
  beginning of the control span. Only the declared leaf is accepted. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def controlBound (op : Alu) (w : Registers) :=
  put (put (put w 13 4096) 13 (op.plus 4096 1)) 17 (op.plus 0 0)

def controlMask (op : Alu) (w : Registers) :=
  put (put w 13 (op.mask (w 14) 31)) 30 (op.plus 0 1)

def tagRegs (op : Alu) (w : Registers) (b : Nat) :=
  put (put w 13 b) 17 (op.plus 0 0xdb)

structure AuthLeafCode (code : List Insn) (start : Nat) : Prop where
  bound : ∀ op w, runSegment code op 4 (start+105) w =
    let t := controlBound op w
    if t 13 < w 14 then .tail (address (start+194)) t else .tail (address (start+109)) t
  mask : ∀ op w, runSegment code op 3 (start+109) w =
    let t := controlMask op w
    if t 13 ≠ t 30 then .tail (address (start+194)) t else .tail (address (start+112)) t
  tag : ∀ op w, runSegment code op 3 (start+112) w =
    .read 1 (op.plus (w 5) 0) fun b =>
    let t := tagRegs op w b
    if b ≠ t 17 then .tail (address (start+193)) t else .tail (address (start+115)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
