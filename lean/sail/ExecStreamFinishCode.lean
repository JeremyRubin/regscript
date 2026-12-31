import WalkExtendedStreamCode

/-! Resume an explicit state, account for the hash and write the selected result. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Stream

noncomputable section

open Verifier

def resumeRegs (op : Alu) (w : Registers) :=
  let y0 := op.ltU 0 (w 14)
  let y1 := op.mask (w 15) 1
  let y2 := op.plus (w 2) 192
  let y3 := op.plus (w 2) 17
  let y4 := op.plus (w 19) 0
  let y5 := op.plus (w 18) 0
  let w := put (put (put w 14 y0) 15 y1) 12 y2
  put (put (put w 16 y3) 11 y4) 13 y5

def resumedRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 10) 0
  put w 13 y0

def recordRegs (op : Alu) (w : Registers) (x0 x1 : Nat) :=
  let y0 := op.signed 32 x0
  let y1 := op.signed 32 x1
  let y2 := op.plus y0 (w 23)
  let y3 := op.plus y1 1
  let w := put (put (put w 10 y0) 11 y1) 10 y2
  put w 11 y3

def truncateRegs (w : Registers) (x0 : Nat) :=
  put w 13 x0

def writeRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 2) 17
  let y1 := op.plus (w 8) 0
  let y2 := op.plus (w 9) 0
  put (put (put w 12 y0) 10 y1) 11 y2

def failureRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus 0 0
  put w 10 y0

structure FinishCode (code : List Insn) (start sha writer : Nat) : Prop where
  resume : ∀ op w, runSegment code op 7 (start+467) w =
    .tail (address (start+483)) (resumeRegs op w)
  shaCall : Replay.callTarget code (start+483) = some (address sha)
  resumed : ∀ op w, runSegment code op 2 (start+485) w =
    let t := resumedRegs op w
    if (w 10) = 0 then .tail (address (start+501)) t else .tail (address (start+487)) t
  record : ∀ op w, runSegment code op 7 (start+487) w =
    .read 4 (op.plus (w 8) 32) fun x0 =>
    .read 4 (op.plus (w 8) 28) fun x1 =>
    .write 4 (op.plus (w 8) 28) (op.low (op.plus (op.signed 32 x1) 1)) <|
    .write 4 (op.plus (w 8) 32) (op.low (op.plus (op.signed 32 x0) (w 23))) <|
    let t := recordRegs op w x0 x1
    if (op.signedKey (w 22)) ≥ (op.signedKey 0) then .tail (address (start+495)) t else .tail (address (start+494)) t
  truncate : ∀ op w, runSegment code op 1 (start+494) w =
    .read 1 (op.plus (w 2) 1237) fun x0 =>
    .tail (address (start+495)) (truncateRegs w x0)
  write : ∀ op w, runSegment code op 3 (start+495) w =
    .tail (address (start+498)) (writeRegs op w)
  writeCall : Replay.callTarget code (start+498) = some (address writer)
  done : ∀ w, runSegment code rv 1 (start+500) w =
    .tail (address (start+502)) w
  failure : ∀ op w, runSegment code op 1 (start+501) w =
    .tail (address (start+502)) (failureRegs op w)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream
