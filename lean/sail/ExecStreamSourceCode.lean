import WalkExtendedStreamCode

/-! Select the initial state or borrow the explicit selector before reading the vector. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Stream

noncomputable section

open Verifier

def stateRegs (op : Alu) (w : Registers) (x0 x1 x2 : Nat) :=
  let y3 := op.plus 0x1c000 (2^64-1392)
  let y5 := op.mask x0 127
  let y6 := op.plus 0 32
  let w := put (put (put w 11 0x1c000) 12 x0) 13 x1
  let w := put (put (put w 11 y3) 14 x2) 11 y5
  put w 12 y6

def selectStateRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 2) 1216
  let y1 := op.plus (w 8) 0
  put (put w 12 y0) 10 y1

def foundRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 10) 0
  let y1 := op.plus 0 0
  put (put w 11 y0) 10 y1

def widthCheckRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y1 := op.plus x0 (2^64-40)
  let y2 := op.plus 0 63
  put (put (put w 11 x0) 11 y1) 12 y2

def reloadRegs (w : Registers) (x0 : Nat) :=
  put w 10 x0

def prepareRegs (op : Alu) (w : Registers) :=
  let y0 := op.mask (w 10) 255
  let y1 := op.plus (w 2) 192
  let y2 := op.plus (w 2) 120
  let y3 := op.plus (w 2) 128
  let y4 := op.plus (w 8) 0
  let y5 := op.plus (w 18) 0
  let w := put (put (put w 12 y0) 13 y1) 14 y2
  put (put (put w 15 y3) 10 y4) 11 y5

structure SourceCode (code : List Insn) (start source segments : Nat) : Prop where
  state : ∀ op w, runSegment code op 10 (start+213) w =
    .read 1 (op.plus (w 2) 1236) fun x0 =>
    .read 8 (op.plus 0x1c000 (2^64-1392)) fun x1 =>
    .read 8 (op.plus (op.plus 0x1c000 (2^64-1392)) 8) fun x2 =>
    .write 8 (op.plus (w 2) 1216) x1 <|
    .write 8 (op.plus (w 2) 1224) x2 <|
    let t := stateRegs op w x0 x1 x2
    if (op.mask x0 127) = (op.plus 0 32) then .tail (address (start+235)) t else .tail (address (start+223)) t
  selectState : ∀ op w, runSegment code op 2 (start+223) w =
    .tail (address (start+225)) (selectStateRegs op w)
  sourceCall : Replay.callTarget code (start+225) = some (address source)
  found : ∀ op w, runSegment code op 3 (start+227) w =
    let t := foundRegs op w
    if (op.plus (w 10) 0) = 0 then .tail (address (start+502)) t else .tail (address (start+230)) t
  widthCheck : ∀ op w, runSegment code op 4 (start+230) w =
    .read 8 (op.plus (w 2) 1224) fun x0 =>
    let t := widthCheckRegs op w x0
    if (op.plus 0 63) < (op.plus x0 (2^64-40)) then .tail (address (start+502)) t else .tail (address (start+234)) t
  reload : ∀ op w, runSegment code op 1 (start+234) w =
    .read 1 (op.plus (w 2) 1238) fun x0 =>
    .tail (address (start+235)) (reloadRegs w x0)
  prepare : ∀ op w, runSegment code op 6 (start+235) w =
    .tail (address (start+241)) (prepareRegs op w)
  segmentsCall : Replay.callTarget code (start+241) = some (address segments)
  returned : ∀ w, runSegment code rv 1 (start+243) w =
    if (w 10) = 0 then .tail (address (start+502)) w else .tail (address (start+244)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream
