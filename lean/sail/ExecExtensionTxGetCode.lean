import ExecExtensionWordCode

namespace RegScript.RV64.SailProof.ExtensionOp.TxGet

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def slots : List (Nat × Nat) := [(1,56), (8,48), (9,40), (18,32)]

def setup (op : Alu) (w : Registers) :=
  let t := put (put w 18 (op.plus (w 13) 0)) 8 (op.plus (w 12) 0)
  put (put t 9 (op.plus (w 10) 0)) 10 (op.plus 0 6)

def request (op : Alu) (w : Registers) (user index field out pc : Nat) :=
  let t := put (put w 10 user) 12 index
  put (put (put t 13 (op.plus (w 2) out)) 11 field) 1 (address pc)

def charged (op : Alu) (w : Registers) (spent data : Nat) :=
  let t := put (put (put w 14 (op.signed 32 spent)) 11 (op.subWord (w 11) (w 10))) 12 data
  put t 10 (op.plus (t 14) (w 10))

structure Code (code : List Insn) (start word write : Nat) : Prop where
  push : ∀ op v, runSegment code op 5 start v =
    let f := op.plus (v 2) (2^64-64)
    Spill.save op v f (.tail (address (start+5)) (put v 2 f)) slots
  indexed : ∀ op w, runSegment code op 6 (start+5) w =
    let t := setup op w
    .write 8 (op.plus (w 2) 24) 0 <|
      if w 13 < t 10 then .tail (address (start+16)) t else .tail (address (start+11)) t
  args : ∀ op w, runSegment code op 2 (start+11) w =
    .tail (address (start+13)) (put (put w 12 (op.plus (w 2) 24)) 10 (op.plus (w 9) 0))
  read : Replay.callTarget code (start+13) = some (address word)
  valid : ∀ w, runSegment code rv 1 (start+15) w =
    if w 10 = 0 then .tail (address (start+48)) w else .tail (address (start+16)) w
  lookup : ∀ op w, runSegment code op 5 (start+16) w =
    .read 8 (op.plus (w 9) 8) fun table =>
    .read 8 (op.plus table 80) fun target =>
    .write 8 (op.plus (w 2) 8) 0 <|
    .write 8 (op.plus (w 2) 16) 0 <|
      let t := put (put w 10 table) 14 target
      if target = 0 then .tail (address (start+36)) t else .tail (address (start+21)) t
  invoke : ∀ op w, runSegment code op 5 (start+21) w =
    .read 8 (op.plus (w 10) 0) fun user =>
    .read 8 (op.plus (w 2) 24) fun index =>
      dispatch code.length (jalrTarget (w 14) 0)
        (request op w user index (op.plus (w 18) 0) 8 (start+26)) (runSegment code op 0)
  present : ∀ op w, runSegment code op 3 (start+26) w =
    let t := put (put w 11 (op.plus (w 10) 0)) 10 (op.plus 0 0)
    if t 11 = 0 then .tail (address (start+48)) t else .tail (address (start+29)) t
  size : ∀ op w, runSegment code op 3 (start+29) w =
    .read 8 (op.plus (w 2) 16) fun n =>
      let t := put (put w 13 n) 11 (op.plus 0 520)
      if t 11 < n then .tail (address (start+48)) t else .tail (address (start+32)) t
  budget : ∀ op w, runSegment code op 4 (start+32) w =
    .read 4 (op.plus (w 9) 20) fun left =>
      let t := put (put w 11 left) 10 (op.plus (w 13) 7)
      let t := put t 10 (op.right (t 10) 3)
      if left ≥ t 10 then .tail (address (start+38)) t else .tail (address (start+36)) t
  reject : ∀ w, runSegment code rv 2 (start+36) w = .tail (address (start+48)) (put w 10 0)
  charge : ∀ op w, runSegment code op 8 (start+38) w =
    .read 4 (op.plus (w 9) 16) fun spent =>
    .read 8 (op.plus (w 2) 8) fun data =>
      let t := charged op w spent data
      .write 4 (op.plus (w 9) 16) (op.low (t 10)) <|
      .write 4 (op.plus (w 9) 20) (op.low (t 11)) <|
        .tail (address (start+46)) (put (put t 10 (op.plus (w 9) 0)) 11 (op.plus (w 8) 0))
  commit : Replay.callTarget code (start+46) = some (address write)
  pop : Link.Epilogue code (start+48) 64 slots

structure Route (code : List Insn) (start txget : Nat) : Prop where
  args : ∀ op w, runSegment code op 3 (start+414) w =
    .tail (address (start+417))
      (put (put (put w 10 (op.plus (w 8) 0)) 11 (op.plus (w 18) 0)) 12 (op.plus (w 9) 0))
  call : Replay.callTarget code (start+417) = some (address txget)
  resume : ∀ w, runSegment code rv 1 (start+419) w = .tail (address (start+502)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.TxGet
