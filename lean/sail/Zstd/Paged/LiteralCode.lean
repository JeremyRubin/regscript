import Link.Image
import Link.Effects

/-! Paged Huffman decoding reloads the frame on every symbol. A
    group writes at most five bytes before checking its bit budget. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

noncomputable section

def choose (op : Alu) (u : Registers) :=
  put (put u 17 (op.plus 0 5)) 16 (op.plus (u 14) 0)

def align (op : Alu) (u : Registers) :=
  let neg := op.subWord 0 (u 15)
  let shift := op.mask neg 7
  let v := put (put (put u 17 (op.plus 0 0)) 15 neg) 15 shift
  let v := put v 15 (op.left (u 5) (shift % 64))
  let prior := op.plus (u 16) (2^64-1)
  let high := op.left prior 32
  let offset := op.right high 32
  let last := op.plus (u 10) offset
  let v := put (put (put v 5 prior) 5 high) 5 offset
  put (put v 5 last) 5 (op.plus last 1)

def codeAddress (op : Alu) (u : Registers) (log work : Nat) :=
  let shift := op.subWord (u 24) (op.signed 32 log)
  let index := op.right (u 15) (shift % 64)
  op.plus (op.plus (op.plus work (u 25)) (op.left index 1)) 1024

def decodeSymbol (op : Alu) (u : Registers) (log work entry : Nat) :=
  let v := put (put u 6 (op.signed 32 log)) 7 work
  let shift := op.subWord (u 24) (op.signed 32 log)
  let base := op.plus work (u 25)
  let v := put (put v 6 shift) 7 base
  let index := op.right (u 15) (shift % 64)
  let v := put (put v 6 index) 6 (op.left index 1)
  let v := put (put v 6 (op.plus base (op.left index 1))) 6 entry
  let v := put (put v 7 (op.right entry 8)) 28 (op.mask entry 255)
  let v := put (put v 10 (op.plus (u 10) 1)) 15 (op.left (u 15) (entry % 64))
  put v 17 (op.addWord (u 17) (op.mask entry 255))

structure ChunkCode (code : List Insn) (start : Nat) : Prop where
  choose : ∀ op u, runSegment code op 3 (start+150) u =
    let v := Literal.choose op u
    if u 14 < op.plus 0 5 then .tail (address (start+154)) v else .tail (address (start+153)) v
  cap : ∀ op u, runSegment code op 1 (start+153) u =
    .tail (address (start+154)) (put u 16 (op.plus 0 5))
  align : ∀ op u, runSegment code op 9 (start+154) u =
    .tail (address (start+163)) (Literal.align op u)

structure SymbolCode (code : List Insn) (start : Nat) : Prop where
  symbol : ∀ op u, runSegment code op 15 (start+163) u =
    .read 4 (op.plus (u 18) 8) fun log =>
    .read 8 (op.plus (u 18) 0) fun work =>
    .read 2 (codeAddress op u log work) fun entry =>
    .write 1 (op.plus (u 10) 0) (op.byte (op.right entry 8)) <|
      let v := decodeSymbol op u log work entry
      if op.plus (u 10) 1 ≠ u 5 then .tail (address (start+163)) v else .tail (address (start+178)) v

structure DebitCode (code : List Insn) (start : Nat) : Prop where
  reload : ∀ op u, runSegment code op 2 (start+178) u =
    .read 4 (op.plus (u 13) 24) fun left =>
      let v := put u 15 (op.signed 32 left)
      if op.signed 32 left < u 17 then .tail (address (start+347)) v else .tail (address (start+180)) v
  commit : ∀ op u, runSegment code op 4 (start+180) u =
    let remain := op.subWord (u 14) (u 16)
    let bits := op.subWord (u 15) (u 17)
    let v := put (put u 14 remain) 15 bits
    .write 4 (op.plus (u 13) 24) (op.low bits) <|
      if remain ≠ 0 then .tail (address (start+112)) v else .tail (address (start+184)) v

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
