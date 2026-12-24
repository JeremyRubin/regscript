import Link.Epilogue
import Link.Spills
import Link.Fill
import Link.Move
import Link.Host
import RegScript.RV.Transfer

/-! Linked resident emit_literals path. A one-byte raw literal is copied
  inline. The two larger operations invoke memcpy and memset. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

def slots : List (Nat × Nat) :=
  [(1,104),(8,96),(9,88),(18,80),(19,72),(20,64),(21,56),(22,48),
   (23,40),(24,32),(25,24),(26,16),(27,8)]

def init (op : Alu) (w : Registers) (tape : Nat) :=
  let r := put (put w 8 (op.plus (w 13) 0)) 9 (op.plus (w 12) 0)
  put (put (put r 19 (op.plus (w 11) 0)) 18 (op.plus (w 10) 0)) 10 tape

def select (op : Alu) (w : Registers) (pos dst kind : Nat) :=
  let r := put (put (put w 10 pos) 12 dst) 11 (op.signed 32 kind)
  put (put r 13 (op.plus pos (w 8))) 10 (op.plus dst pos)

structure EntryCode (code : List Insn) (start : Nat) : Prop where
  enter : ∀ op w, runSegment code op 16 start w =
    let sp := op.plus (w 2) (2^64-112)
    let t := put (put w 2 sp) 20 (op.plus 0 1)
    Spill.save op w sp (if w 13 = 0 then .tail (address (start+360)) t
      else .tail (address (start+16)) t) slots
  tape : ∀ op w, runSegment code op 6 (start+16) w =
    .read 8 (op.plus (w 11) 16) fun x =>
      let t := init op w x
      if x = 0 then .tail (address (start+216)) t else .tail (address (start+22)) t
  resident : ∀ op w, runSegment code op 7 (start+216) w =
    .read 4 (op.plus (w 19) 8) fun pos =>
      .read 8 (op.plus (w 19) 0) fun dst =>
        .read 4 (op.plus (w 9) 8) fun kind =>
          let t := select op w pos dst kind
          .write 4 (op.plus (w 19) 8) (op.low (op.plus pos (w 8))) <|
          if op.signed 32 kind = 0 then .tail (address (start+232)) t
          else .tail (address (start+223)) t

structure TransferCode (code : List Insn) (start : Nat) : Prop where
  rle : ∀ op w, runSegment code op 2 (start+223) w =
    let t := put w 12 (op.plus 0 1)
    if w 11 ≠ op.plus 0 1 then .tail (address (start+238)) t else .tail (address (start+225)) t
  fill : ∀ op w, runSegment code op 4 (start+225) w =
    .read 8 (op.plus (w 9) 0) fun src =>
      .read 1 (op.plus src 0) fun byte =>
        let n := op.left (w 8) 32
        .tail (address (start+229))
          (put (put (put (put w 11 src) 11 byte) 12 n) 12 (op.right n 32))
  memset : Replay.callTarget code (start+229) = some (address 49153)
  raw : ∀ op w, runSegment code op 3 (start+232) w =
    .read 8 (op.plus (w 9) 0) fun src =>
      let t := put (put w 11 src) 18 (op.plus 0 1)
      if w 8 ≠ op.plus 0 1 then .tail (address (start+349)) t else .tail (address (start+235)) t
  byte : ∀ op w, runSegment code op 3 (start+235) w =
    .read 1 (op.plus (w 11) 0) fun b =>
      .write 1 (op.plus (w 10) 0) (op.byte b) (.tail (address (start+354)) (put w 11 b))
  copy : ∀ op w, runSegment code op 3 (start+349) w =
    let n := op.left (w 8) 32
    let len := op.right n 32
    .tail (address (start+352)) (put (put (put w 12 n) 18 len) 12 (op.plus len 0))
  memcpy : Replay.callTarget code (start+352) = some (address 49152)

structure ReturnCode (code : List Insn) (start : Nat) : Prop where
  filled : ∀ op w, runSegment code op 1 (start+231) w = .tail (address (start+357)) w
  copied : ∀ op w, runSegment code op 3 (start+354) w =
    .read 8 (op.plus (w 9) 0) fun src =>
      let next := op.plus src (w 18)
      .write 8 (op.plus (w 9) 0) next (.tail (address (start+357)) (put (put w 10 src) 10 next))
  drain : ∀ op w, runSegment code op 3 (start+357) w =
    .read 4 (op.plus (w 9) 12) fun n =>
      let left := op.subWord (op.signed 32 n) (w 8)
      .write 4 (op.plus (w 9) 12) (op.low left)
        (.tail (address (start+360)) (put (put w 10 (op.signed 32 n)) 10 left))
  result : ∀ op w, runSegment code op 1 (start+360) w =
    .tail (address (start+361)) (put w 10 (op.plus (w 20) 0))
  pop : Link.Epilogue code (start+361) 112 slots

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
