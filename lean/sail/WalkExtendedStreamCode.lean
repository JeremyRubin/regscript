import WalkExtendedByte

/-! The stream decoder stores mode, width, count and framing on the
stack. Scan and execution branch apart only after decoding the count. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

def width (op : Alu) (field : Nat) := op.plus (op.mask field 31) 1

def initialRegs (op : Alu) (w : Registers) (field : Nat) :=
  let t := put (put w 10 field) 11 (op.plus 0 160)
  put (put (put t 12 (op.mask field 31)) 10 (op.right field 5)) 12 (width op field)

def adjusted (op : Alu) (n : Nat) := op.mask (op.plus n (2^64-8)) 255
def short (op : Alu) (n : Nat) := op.plus (op.mask n 7) (2^64-1)

structure Stream (code : List Insn) (ext byte : Nat) : Prop where
  header : ByteCall code byte (ext+26) 1240 (ext+501)
  fields : ∀ op w, runSegment code op 10 (ext+31) w =
    .read 1 (op.plus (w 2) 1240) fun n =>
      let t := initialRegs op w n
      .write 1 (op.plus (w 2) 1236) (op.byte (op.plus 0 160))
      (.write 1 (op.plus (w 2) 1237) (op.byte (width op n))
      (.write 1 (op.plus (w 2) 1238) (op.byte (op.right n 5))
      (.write 1 (op.plus (w 2) 1239) (op.byte 0)
        (if op.right n 5 = 0 then .tail (address (ext+171)) t else .tail (address (ext+41)) t))))
  mode : ∀ w, runSegment code rv 1 (ext+41) w =
    if w 19 = 0 then .tail (address (ext+213)) w else .tail (address (ext+42)) w
  size : ∀ op w, runSegment code op 2 (ext+42) w =
    .tail (address (ext+166)) (put w 11 (op.mask (w 10) 255))
  metadata : ByteCall code byte (ext+171) 1240 (ext+501)
  limit : ∀ op w, runSegment code op 3 (ext+176) w =
    .read 1 (op.plus (w 2) 1240) fun n =>
      let t := put (put w 10 n) 11 (op.plus 0 199)
      if op.plus 0 199 < n then .tail (address (ext+501)) t else .tail (address (ext+179)) t
  flag : ∀ op w, runSegment code op 3 (ext+179) w =
    let t := put w 11 (op.right (w 10) 7)
    .write 1 (op.plus (w 2) 1239) (op.byte (op.right (w 10) 7))
      (if w 10 = 0 then .tail (address (ext+404)) t else .tail (address (ext+182)) t)
  count : ∀ op w, runSegment code op 4 (ext+182) w =
    let t := put (put (put w 11 (op.plus (w 10) (2^64-8))) 11 (adjusted op (w 10))) 12 (op.plus 0 184)
    if op.plus 0 184 ≥ adjusted op (w 10) then .tail (address (ext+404)) t
      else .tail (address (ext+186)) t
  normal : ∀ op w, runSegment code op 3 (ext+404) w =
    let n := op.mask (w 10) 127
    .write 1 (op.plus (w 2) 1238) (op.byte n) (.tail (address (ext+41)) (put w 10 n))
  state : ByteCall code byte (ext+186) 1236 (ext+501)
  iv : ∀ op w, runSegment code op 3 (ext+191) w =
    .read 1 (op.plus (w 2) 1236) fun n =>
      let t := put (put w 10 (op.signed 8 n)) 11 (op.plus 0 (2^64-96))
      if op.signed 8 n = op.plus 0 (2^64-96) then .tail (address (ext+501)) t
        else .tail (address (ext+194)) t
  sign : ∀ op w, runSegment code op 1 (ext+194) w =
    if op.signedKey (w 10) < op.signedKey 0 then .tail (address (ext+198)) w
      else .tail (address (ext+195)) w
  update : ∀ op w, runSegment code op 3 (ext+195) w =
    .read 1 (op.plus (w 2) 1237) fun n =>
      let t := put (put w 10 n) 11 (op.plus 0 1)
      if n ≠ op.plus 0 1 then .tail (address (ext+501)) t else .tail (address (ext+198)) t
  simple : ∀ op w, runSegment code op 6 (ext+198) w =
    .read 1 (op.plus (w 2) 1240) fun n =>
      let t := put (put (put (put w 10 n) 10 (op.mask n 7)) 10 (short op n)) 11 (op.plus 0 6)
      .write 1 (op.plus (w 2) 1238) (op.byte (short op n))
        (if short op n ≠ op.plus 0 6 then .tail (address (ext+41)) t else .tail (address (ext+204)) t)
  large : ByteCall code byte (ext+204) 1238 (ext+501)
  long : ∀ op w, runSegment code op 3 (ext+209) w =
    .read 1 (op.plus (w 2) 1238) fun n =>
      let t := put (put w 10 n) 11 (op.plus 0 5)
      if op.plus 0 5 < n then .tail (address (ext+41)) t else .tail (address (ext+212)) t
  reject : ∀ w, runSegment code rv 1 (ext+212) w = .tail (address (ext+501)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
