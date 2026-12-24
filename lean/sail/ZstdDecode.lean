import ZstdDirect

/-! Decode saves the input by value. It passes a pointer to that local
  copy and a pointer into Output to read_prefix. The resident branch
  uses the updated copy as the compressed block's input. -/
namespace RegScript.RV64.SailProof.ZstdOp

noncomputable section

def decodeSlots : List (Nat × Nat) :=
  [(1,248),(8,240),(9,232),(18,224),(19,216),(20,208),(21,200),(22,192),
   (23,184),(24,176),(25,168),(26,160),(27,152)]

def prefixRegs (op : Alu) (w : Registers) :=
  let tape := op.plus (w 8) 16
  put (put (put (put w 18 (op.plus (w 10) 0)) 9 tape)
    10 (op.plus (w 2) 136)) 11 (op.plus tape 0)

structure DecodeCode (code : List Insn) (decoder reader : Nat) : Prop where
  enter : ∀ op w, runSegment code op 17 decoder w =
    let sp := op.plus (w 2) (2^64-256)
    let t := put w 2 sp
    Spill.save op w sp
      (.write 8 (op.plus sp 136) (w 11) <| .write 8 (op.plus sp 144) (w 12) <|
        if w 10 = 0 then .tail (address (decoder+127)) t else .tail (address (decoder+17)) t)
      decodeSlots
  output : ∀ op w, runSegment code op 3 (decoder+17) w =
    .read 8 (op.plus (w 13) 0) fun base =>
      let t := put (put w 8 (op.plus (w 13) 0)) 11 base
      if base = 0 then .tail (address (decoder+126)) t else .tail (address (decoder+20)) t
  size : ∀ op w, runSegment code op 2 (decoder+20) w =
    .read 4 (op.plus (w 8) 12) fun n =>
      let t := put w 11 (op.signed 32 n)
      if op.signed 32 n = 0 then .tail (address (decoder+126)) t else .tail (address (decoder+22)) t
  prepare : ∀ op w, runSegment code op 4 (decoder+22) w =
    .tail (address (decoder+26)) (prefixRegs op w)
  call : Replay.callTarget code (decoder+26) = some (address reader)
  compare : ∀ op w, runSegment code op 2 (decoder+28) w =
    .read 4 (op.plus (w 8) 12) fun n =>
      let t := put w 11 (op.signed 32 n)
      if w 10 ≠ op.signed 32 n then .tail (address (decoder+126)) t
      else .tail (address (decoder+30)) t
  reject : ∀ op w, runSegment code op 1 (decoder+126) w =
    .tail (address (decoder+127)) (put w 10 (op.plus 0 0))
  pop : Link.Epilogue code (decoder+127) 256 decodeSlots

def frameRegs (op : Alu) (w : Registers) (tape len : Nat) :=
  let one := op.plus 0 1
  let head := put (put (put (put w 14 (op.plus (w 10) 0)) 10 one) 11 (op.plus 0 8)) 13 tape
  let recent := op.left one 34
  put (put (put head 10 recent) 10 (op.plus recent 1)) 12 len

def blockRegs (op : Alu) (w : Registers) (data : Nat) :=
  put (put (put w 11 data) 10 (op.plus (w 2) 96)) 13 (op.plus (w 8) 0)

structure ResidentCode (code : List Insn) (decoder block : Nat) : Prop where
  frame : ∀ op w, runSegment code op 14 (decoder+30) w =
    .read 8 (op.plus (w 9) 0) fun tape =>
      .write 8 (op.plus (w 2) 120) (op.plus (op.left (op.plus 0 1) 34) 1) <|
      .write 8 (op.plus (w 2) 128) (op.plus 0 8) <|
      .read 8 (op.plus (w 2) 144) fun len =>
        let t := frameRegs op w tape len
        .write 8 (op.plus (w 2) 96) (w 18) <|
        .write 8 (op.plus (w 2) 104) 0 <|
        .write 4 (op.plus (w 2) 112) (op.low 0) <|
        .write 4 (op.plus (w 2) 116) (op.low 0) <|
        if tape = 0 then .tail (address (decoder+114)) t else .tail (address (decoder+44)) t
  prepare : ∀ op w, runSegment code op 3 (decoder+114) w =
    .read 8 (op.plus (w 2) 136) fun data =>
      .tail (address (decoder+117)) (blockRegs op w data)
  call : Replay.callTarget code (decoder+117) = some (address block)
  status : ∀ op w, runSegment code op 1 (decoder+119) w =
    (if w 10 = 0 then .tail (address (decoder+127)) w else .tail (address (decoder+120)) w)
  check : ∀ op w, runSegment code op 5 (decoder+120) w =
    .read 4 (op.plus (w 8) 8) fun pos =>
      .read 4 (op.plus (w 8) 12) fun len =>
        let t := put (put w 10 (op.signed 32 pos)) 11 (op.signed 32 len)
        let x := op.xor (op.signed 32 pos) (op.signed 32 len)
        .tail (address (decoder+127)) (put (put t 10 x) 10 (op.ltU x 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
