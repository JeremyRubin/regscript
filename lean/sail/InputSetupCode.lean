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
  put (put (put w 10 (op.plus (w 2) 96)) 12 (op.plus 0 336)) 11 (op.plus 0 0)

def machineRegs (op : Alu) (w : Registers) (slot stream len bytes p env : Nat) : Registers :=
  let t := put (put (put w 10 slot) 11 stream) 12 len
  let t := put (put t 10 bytes) 10 (op.plus 0 33)
  let t := put t 10 (op.left (t 10) 33)
  put (put (put t 13 (op.plus (t 10) 1)) 10 p) 10 env

structure SetupCode (code : List Insn) (start : Nat) : Prop where
  auth : ∀ op w, runSegment code op 1 (start+140) w =
    if w 10 = 0 then .tail (address (start+193)) w else .tail (address (start+141)) w
  args : ∀ op w, runSegment code op 3 (start+141) w =
    .tail (address (start+144)) (clearArgs op w)
  clear : Replay.callTarget code (start+144) = some (address 49153)
  machine : ∀ op w, runSegment code op 16 (start+146) w =
    .read 8 (op.plus (w 2) 32) fun slot =>
    .read 8 (op.plus slot 0) fun stream =>
    .read 8 (op.plus slot 8) fun len =>
    .write 8 (op.plus (w 2) 152) (w 8) <|
    .read 8 (op.plus (w 2) 24) fun bytes =>
    .write 8 (op.plus (w 2) 160) bytes <|
    .read 8 (op.plus (w 2) 48) fun p =>
    .write 8 (op.plus (w 2) 80) p <|
    .read 8 (op.plus (w 2) 8) fun env =>
    .write 8 (op.plus (w 2) 88) env <|
    .write 8 (op.plus (w 2) 120) stream <|
    .write 8 (op.plus (w 2) 128) len <|
    .write 8 (op.plus (w 2) 400) (op.plus (op.left (op.plus 0 33) 33) 1) <|
    .tail (address (start+162)) (machineRegs op w slot stream len bytes p env)
  pooled : ∀ op w, runSegment code op 2 (start+162) w =
    .read 8 (op.plus (w 2) 40) fun q =>
    if q = 0 then .tail (address (start+167)) (put w 10 q)
    else .tail (address (start+164)) (put w 10 q)
  ticks : ∀ op w, runSegment code op 3 (start+164) w =
    .read 8 (op.plus (w 2) 40) fun q =>
    .read 4 (op.plus q 0) fun ticks =>
    .tail (address (start+184)) (put (put w 10 q) 10 (op.signed 32 ticks))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
