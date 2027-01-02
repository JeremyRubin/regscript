import ExecExtensionWordCode

namespace RegScript.RV64.SailProof.ExtensionOp.TxGet

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def request (op : Alu) (w : Registers) (user index field out pc : Nat) :=
  let t := put (put w 10 user) 12 index
  put (put (put t 13 (op.plus (w 2) out)) 11 field) 1 (address pc)

structure Code (code : List Insn) (start word write : Nat) : Prop where
  indexed : ∀ op w, runSegment code op 3 (start+81) w =
    let t := put w 11 (op.plus 0 6)
    .write 8 (op.plus (w 2) 192) 0 <|
      if t 11 < w 10 then .tail (address (start+90)) t else .tail (address (start+84)) t
  args : ∀ op w, runSegment code op 3 (start+84) w =
    .tail (address (start+87))
      (put (put (put w 12 (op.plus (w 2) 192)) 10 (op.plus (w 8) 0)) 11 (op.plus (w 18) 0))
  read : Replay.callTarget code (start+87) = some (address word)
  valid : ∀ w, runSegment code rv 1 (start+89) w =
    if w 10 = 0 then .tail (address (start+530)) w else .tail (address (start+90)) w
  lookup : ∀ op w, runSegment code op 5 (start+90) w =
    .read 8 (op.plus (w 8) 8) fun table =>
    .read 8 (op.plus table 80) fun target =>
    .write 8 (op.plus (w 2) 1240) 0 <|
    .write 8 (op.plus (w 2) 1248) 0 <|
      let t := put (put w 10 table) 14 target
      if target = 0 then .tail (address (start+529)) t else .tail (address (start+95)) t
  invoke : ∀ op w, runSegment code op 5 (start+95) w =
    .read 8 (op.plus (w 10) 0) fun user =>
    .read 8 (op.plus (w 2) 192) fun index =>
      dispatch code.length (jalrTarget (w 14) 0)
        (request op w user index (op.plus (w 20) 0) 1240 (start+100)) (runSegment code op 0)
  present : ∀ op w, runSegment code op 3 (start+100) w =
    let t := put (put w 11 (op.plus (w 10) 0)) 10 (op.plus 0 0)
    if t 11 = 0 then .tail (address (start+530)) t else .tail (address (start+103)) t
  size : ∀ op w, runSegment code op 3 (start+103) w =
    .read 8 (op.plus (w 2) 1248) fun n =>
      let t := put (put w 13 n) 11 (op.plus 0 520)
      if t 11 < n then .tail (address (start+530)) t else .tail (address (start+106)) t
  writerArgs : ∀ op w, runSegment code op 3 (start+106) w =
    .read 8 (op.plus (w 2) 1240) fun data =>
      .tail (address (start+109)) (put (put (put w 12 data) 10 (op.plus (w 8) 0)) 11 (op.plus (w 9) 0))
  commit : Replay.callTarget code (start+109) = some (address write)
  resume : ∀ w, runSegment code rv 1 (start+111) w = .tail (address (start+530)) w
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.TxGet
