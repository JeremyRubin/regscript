import ExecExtensionTxGetCode

namespace RegScript.RV64.SailProof.ExtensionOp.LoadPath

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def args (op : Alu) (w : Registers) :=
  let t := put w 11 (op.plus (w 2) 2047)
  put (put t 11 (op.plus (t 11) 1241)) 10 (op.plus (w 18) 0)

def request (op : Alu) (w : Registers) (user index start : Nat) :=
  let t := put (put w 10 user) 12 index
  put (put (put t 11 (op.plus 0 256)) 13 (op.plus (w 2) 1240)) 1 (address (start+376))

def row (op : Alu) (w : Registers) (width : Nat) :=
  let t := put (put w 11 (op.left (w 10) 3)) 10 (op.left (w 10) 5)
  let t := put t 10 (op.minus (t 10) (t 11))
  let t := put t 9 (op.plus (w 9) (t 10))
  put (put t 11 (op.signed 32 width)) 10 (op.plus 0 32)

def charged (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put (put w 13 (op.signed 32 spent)) 11 (op.subWord (w 11) (w 10))
  put t 10 (op.plus (t 13) (w 10))

def copying (op : Alu) (w : Registers) (pool storage offset data : Nat) :=
  let t := put (put (put (put w 10 pool) 10 storage) 13 offset) 11 data
  put t 10 (op.plus storage offset)

structure Code (code : List Insn) (start byte word : Nat) : Prop where
  id : ∀ op w, runSegment code op 3 (start+338) w =
    .tail (address (start+341)) (args op w)
  read : Replay.callTarget code (start+341) = some (address byte)
  valid : ∀ w, runSegment code rv 1 (start+343) w =
    if w 10 = 0 then .tail (address (start+518)) w else .tail (address (start+344)) w
  index : ∀ op w, runSegment code op 3 (start+344) w =
    .tail (address (start+347))
      (put (put (put w 12 (op.plus (w 2) 192)) 10 (op.plus (w 8) 0)) 11 (op.plus (w 18) 0))
  operand : Replay.callTarget code (start+347) = some (address word)
  ok : ∀ w, runSegment code rv 1 (start+349) w =
    if w 10 = 0 then .tail (address (start+518)) w else .tail (address (start+350)) w
  bank : ∀ op w, runSegment code op 4 (start+350) w =
    .read 8 (op.plus (w 8) 344) fun pool =>
    .read 1 (op.plus (w 20) 0) fun id =>
    .read 4 (op.plus pool 1540) fun count =>
      let t := put (put (put w 9 pool) 10 id) 11 (op.signed 32 count)
      if id ≥ t 11 then .tail (address (start+517)) t else .tail (address (start+354)) t
  width : ∀ op w, runSegment code op 7 (start+354) w =
    .read 4 (op.plus (row op w 0 9) 16) fun width =>
      let t := row op w width
      if t 11 ≠ t 10 then .tail (address (start+517)) t else .tail (address (start+361)) t
  stride : ∀ op w, runSegment code op 2 (start+361) w =
    .read 4 (op.plus (w 9) 20) fun stride =>
      let t := put w 11 (op.signed 32 stride)
      if t 11 ≠ w 10 then .tail (address (start+517)) t else .tail (address (start+363)) t
  capacity : ∀ op w, runSegment code op 5 (start+363) w =
    (.write 8 (op.plus (w 2) 1240) 0 <|
    .write 8 (op.plus (w 2) 1248) 0 <|
    .read 4 (op.plus (w 9) 4) fun cap =>
      let t := put (put w 10 (op.signed 32 cap)) 11 (op.plus 0 128)
      if t 10 < t 11 then .tail (address (start+517)) t else .tail (address (start+368)) t)
  lookup : ∀ op w, runSegment code op 3 (start+368) w =
    .read 8 (op.plus (w 8) 8) fun table =>
    .read 8 (op.plus table 80) fun target =>
      let t := put (put w 10 table) 14 target
      if target = 0 then .tail (address (start+517)) t else .tail (address (start+371)) t
  invoke : ∀ op w, runSegment code op 5 (start+371) w =
    .read 8 (op.plus (w 10) 0) fun user =>
    .read 8 (op.plus (w 2) 192) fun index =>
      dispatch code.length (jalrTarget (w 14) 0)
        (request op w user index start) (runSegment code op 0)
  present : ∀ op w, runSegment code op 3 (start+376) w =
    let t := put (put w 11 (op.plus (w 10) 0)) 10 (op.plus 0 0)
    if t 11 = 0 then .tail (address (start+518)) t else .tail (address (start+379)) t
  size : ∀ op w, runSegment code op 3 (start+379) w =
    .read 8 (op.plus (w 2) 1248) fun n =>
      let t := put (put w 12 n) 11 4096
      if t 11 < n then .tail (address (start+518)) t else .tail (address (start+382)) t
  aligned : ∀ op w, runSegment code op 2 (start+382) w =
    let t := put w 11 (op.mask (w 12) 31)
    if t 11 ≠ 0 then .tail (address (start+518)) t else .tail (address (start+384)) t
  budget : ∀ op w, runSegment code op 3 (start+384) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := put (put w 11 left) 10 (op.right (w 12) 3)
      if left < t 10 then .tail (address (start+517)) t else .tail (address (start+387)) t
  charge : ∀ op w, runSegment code op 6 (start+387) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := charged op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 10)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <|
        if w 12 = 0 then .tail (address (start+542)) t else .tail (address (start+393)) t
  copyArgs : ∀ op w, runSegment code op 5 (start+393) w =
    .read 8 (op.plus (w 8) 344) fun pool =>
    .read 8 (op.plus pool 1584) fun storage =>
    .read 4 (op.plus (w 9) 0) fun offset =>
    .read 8 (op.plus (w 2) 1240) fun data =>
      .tail (address (start+398)) (copying op w pool storage offset data)
  copy : Replay.callTarget code (start+398) = some (address 49152)
  depth : ∀ op w, runSegment code op 3 (start+400) w =
    .read 8 (op.plus (w 2) 1248) fun n =>
      .tail (address (start+543)) (put (put w 10 n) 10 (op.right n 5))
  reject : ∀ w, runSegment code rv 1 (start+517) w = .tail (address (start+518)) (put w 10 0)
  empty : ∀ w, runSegment code rv 1 (start+542) w = .tail (address (start+543)) (put w 10 0)
  replace : ∀ op w, runSegment code op 4 (start+543) w =
    (.write 4 (op.plus (w 9) 8) (op.low 0) <|
    .write 4 (op.plus (w 9) 12) (op.low (w 10)) <|
      .tail (address (start+518)) (put w 10 (op.plus 0 1)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.LoadPath
