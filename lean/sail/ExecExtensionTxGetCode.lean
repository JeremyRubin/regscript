import ExecExtensionWordCode

namespace RegScript.RV64.SailProof.ExtensionOp.TxGet

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def slots : List (Nat × Nat) := [(1,56), (8,48), (9,40), (18,32)]

def setup (op : Alu) (w : Registers) :=
  let t := put (put w 18 (op.plus (w 13) 0)) 8 (op.plus (w 12) 0)
  put t 9 (op.plus (w 10) 0)

def request (op : Alu) (w : Registers) (user index field out pc : Nat) :=
  let t := put (put w 10 user) 12 index
  put (put (put t 13 (op.plus (w 2) out)) 11 field) 1 (address pc)

structure Code (code : List Insn) (start word write : Nat) : Prop where
  push : ∀ op v, runSegment code op 5 start v =
    let f := op.plus (v 2) (2^64-64)
    Spill.save op v f (.tail (address (start+5)) (put v 2 f)) slots
  indexed : ∀ op w, runSegment code op 5 (start+5) w =
    let t := setup op w
    .write 8 (op.plus (w 2) 24) 0 <|
      if w 14 = 0 then .tail (address (start+15)) t else .tail (address (start+10)) t
  args : ∀ op w, runSegment code op 2 (start+10) w =
    .tail (address (start+12)) (put (put w 12 (op.plus (w 2) 24)) 10 (op.plus (w 9) 0))
  read : Replay.callTarget code (start+12) = some (address word)
  valid : ∀ w, runSegment code rv 1 (start+14) w =
    if w 10 = 0 then .tail (address (start+38)) w else .tail (address (start+15)) w
  lookup : ∀ op w, runSegment code op 5 (start+15) w =
    .read 8 (op.plus (w 9) 8) fun table =>
    .read 8 (op.plus table 80) fun target =>
    .write 8 (op.plus (w 2) 8) 0 <|
    .write 8 (op.plus (w 2) 16) 0 <|
      let t := put (put w 10 table) 14 target
      if target = 0 then .tail (address (start+37)) t else .tail (address (start+20)) t
  invoke : ∀ op w, runSegment code op 5 (start+20) w =
    .read 8 (op.plus (w 10) 0) fun user =>
    .read 8 (op.plus (w 2) 24) fun index =>
      dispatch code.length (jalrTarget (w 14) 0)
        (request op w user index (op.plus (w 18) 0) 8 (start+25)) (runSegment code op 0)
  present : ∀ op w, runSegment code op 3 (start+25) w =
    let t := put (put w 11 (op.plus (w 10) 0)) 10 (op.plus 0 0)
    if t 11 = 0 then .tail (address (start+38)) t else .tail (address (start+28)) t
  size : ∀ op w, runSegment code op 3 (start+28) w =
    .read 8 (op.plus (w 2) 16) fun n =>
      let t := put (put w 13 n) 11 (op.plus 0 520)
      if t 11 < n then .tail (address (start+38)) t else .tail (address (start+31)) t
  writerArgs : ∀ op w, runSegment code op 3 (start+31) w =
    .read 8 (op.plus (w 2) 8) fun data =>
      .tail (address (start+34)) (put (put (put w 12 data) 10 (op.plus (w 9) 0)) 11 (op.plus (w 8) 0))
  commit : Replay.callTarget code (start+34) = some (address write)
  resume : ∀ w, runSegment code rv 1 (start+36) w = .tail (address (start+38)) w
  pop : Link.Epilogue code (start+38) 64 slots

structure Route (code : List Insn) (start txget : Nat) : Prop where
  args : ∀ op w, runSegment code op 3 (start+430) w =
    .tail (address (start+433))
      (put (put (put w 10 (op.plus (w 8) 0)) 11 (op.plus (w 18) 0)) 12 (op.plus (w 9) 0))
  call : Replay.callTarget code (start+433) = some (address txget)
  resume : ∀ w, runSegment code rv 1 (start+435) w = .tail (address (start+518)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.TxGet
