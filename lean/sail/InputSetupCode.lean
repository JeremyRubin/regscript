import InputSetup
import Link.Fill
import RegScript.RV.Transfer

/-! Instruction boundaries from verify_input's authentication result through
  the pooled tick load. The only external call clears the machine state. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def clearArgs (op : Alu) (w : Registers) : Registers :=
  put (put (put w 10 (op.plus (w 2) 80)) 12 (op.plus 0 344)) 11 (op.plus 0 0)

def machineRegs (op : Alu) (w : Registers) (stream len p : Nat) : Registers :=
  let t := put (put w 11 stream) 12 len
  let t := put (put t 13 (op.plus 0 (2^64-1))) 14 (op.plus 0 33)
  let t := put (put t 10 p) 10 (op.plus 0 0xdb)
  let t := put t 14 (op.left (t 14) 33)
  put t 14 (op.plus (t 14) 1)

structure SetupCode (code : List Insn) (start : Nat) : Prop where
  auth : ∀ op w, runSegment code op 1 (start+157) w =
    if w 10 = 0 then .tail (address (start+261)) w else .tail (address (start+158)) w
  args : ∀ op w, runSegment code op 3 (start+158) w =
    .tail (address (start+161)) (clearArgs op w)
  clear : Replay.callTarget code (start+161) = some (address 49153)
  machine : ∀ op w, runSegment code op 16 (start+163) w =
    .read 8 (op.plus (w 19) 0) fun stream =>
    .read 8 (op.plus (w 19) 8) fun len =>
    .read 8 (op.plus (w 2) 32) fun p =>
    .write 8 (op.plus (w 2) 64) p <|
    .write 8 (op.plus (w 2) 72) (w 20) <|
    .write 8 (op.plus (w 2) 104) stream <|
    .write 8 (op.plus (w 2) 112) len <|
    .write 2 (op.plus (w 2) 134) (op.half (op.plus 0 (2^64-1))) <|
    .write 8 (op.plus (w 2) 144) (w 18) <|
    .write 8 (op.plus (w 2) 152) (w 21) <|
    .write 8 (op.plus (w 2) 392) (op.plus (op.left (op.plus 0 33) 33) 1) <|
    .tail (address (start+179)) (machineRegs op w stream len p)
  declared : ∀ op w, runSegment code op 1 (start+179) w =
    if w 9 ≠ w 10 then .tail (address (start+186)) w else .tail (address (start+180)) w
  pooled : ∀ op w, runSegment code op 2 (start+180) w =
    .read 8 (op.plus (w 2) 24) fun q =>
    if q = 0 then .tail (address (start+238)) (put w 10 q)
    else .tail (address (start+182)) (put w 10 q)
  ticks : ∀ op w, runSegment code op 4 (start+182) w =
    .read 8 (op.plus (w 2) 24) fun q =>
    .read 4 (op.plus q 0) fun ticks =>
    .write 4 (op.plus (w 2) 84) (op.low (op.signed 32 ticks)) <|
    .tail (address (start+253)) (put (put w 10 q) 10 (op.signed 32 ticks))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
