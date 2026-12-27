import InputSetupCode
import InputDebitPay

/-! The standalone branch requests a reservation for exactly one
  descriptor. The stack holds its size, program, budget and tick output. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def reserveArgs (op : Alu) (w : Registers) (size : Nat) :=
  let t := put (put (put w 10 0x3d1000) 11 (op.plus (w 2) 432)) 12 (op.plus 0x3d1000 (2^64-1792))
  let t := put (put t 10 size) 13 (op.plus (w 2) 100)
  put (put (put t 10 (op.plus (w 2) 76)) 11 (op.plus (w 2) 56)) 12 (op.plus 0 1)

structure ReserveCode (c : List Insn) (start reserve : Nat) : Prop where
  args : ∀ op w, runSegment c op 11 (start+167) w =
    .read 8 (op.plus (w 2) 0) fun size =>
    .write 8 (op.plus (w 2) 56) size <|
    .write 8 (op.plus (w 2) 64) (op.plus (w 2) 432) <|
    .write 4 (op.plus (w 2) 76) (op.low (op.plus 0x3d1000 (2^64-1792))) <|
    .tail (address (start+178)) (reserveArgs op w size)
  call : Replay.callTarget c (start+178) = some (address reserve)
  test : ∀ op w, runSegment c op 1 (start+180) w =
    if w 10 = 0 then .tail (address (start+193)) w else .tail (address (start+181)) w
  load : ∀ op w, runSegment c op 3 (start+181) w =
    .read 8 (op.plus (w 2) 440) fun bytes =>
    .write 8 (op.plus (w 2) 24) bytes <|
    .read 4 (op.plus (w 2) 100) fun ticks =>
    .tail (address (start+184)) (put (put w 10 bytes) 10 (op.signed 32 ticks))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
