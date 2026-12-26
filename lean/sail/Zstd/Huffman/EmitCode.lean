import Link.Image
import Link.Effects

/-! Resident Huffman decoding reloads the frame on every symbol. A
    group writes at most five bytes before checking its bit budget. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

def choose (op : Alu) (u : Registers) :=
  put (put u 7 (op.plus 0 5)) 6 (op.plus (u 17) 0)

def align (op : Alu) (u : Registers) :=
  let neg := op.subWord 0 (u 5)
  let shift := op.mask neg 7
  let v := put (put (put u 7 (op.plus 0 0)) 5 neg) 5 shift
  let v := put v 5 (op.left (u 28) (shift % 64))
  let prior := op.plus (u 6) (2^64-1)
  let high := op.left prior 32
  let offset := op.right high 32
  let last := op.plus (u 10) offset
  let v := put (put (put v 28 prior) 28 high) 28 offset
  put (put v 28 last) 28 (op.plus last 1)

def codeAddress (op : Alu) (u : Registers) (log work : Nat) :=
  let shift := op.subWord (u 12) (op.signed 32 log)
  let index := op.right (u 5) (shift % 64)
  op.plus (op.plus (op.plus work (u 13)) (op.left index 1)) 1024

def decodeSymbol (op : Alu) (u : Registers) (log work entry : Nat) :=
  let v := put (put u 29 (op.signed 32 log)) 30 work
  let shift := op.subWord (u 12) (op.signed 32 log)
  let base := op.plus work (u 13)
  let v := put (put v 29 shift) 30 base
  let index := op.right (u 5) (shift % 64)
  let v := put (put v 29 index) 29 (op.left index 1)
  let v := put (put v 29 (op.plus base (op.left index 1))) 29 entry
  let v := put (put v 30 (op.right entry 8)) 31 (op.mask entry 255)
  let v := put (put v 10 (op.plus (u 10) 1)) 5 (op.left (u 5) (entry % 64))
  put v 7 (op.addWord (u 7) (op.mask entry 255))

structure ChunkCode (code : List Insn) (start : Nat) : Prop where
  choose : ∀ op u, runSegment code op 3 (start+301) u =
    let v := Emit.choose op u
    if u 17 < op.plus 0 5 then .tail (address (start+305)) v else .tail (address (start+304)) v
  cap : ∀ op u, runSegment code op 1 (start+304) u =
    .tail (address (start+305)) (put u 6 (op.plus 0 5))
  align : ∀ op u, runSegment code op 9 (start+305) u =
    .tail (address (start+314)) (Emit.align op u)

structure SymbolCode (code : List Insn) (start : Nat) : Prop where
  symbol : ∀ op u, runSegment code op 15 (start+314) u =
    .read 4 (op.plus (u 18) 8) fun log =>
    .read 8 (op.plus (u 18) 0) fun work =>
    .read 2 (codeAddress op u log work) fun entry =>
    .write 1 (op.plus (u 10) 0) (op.byte (op.right entry 8)) <|
      let v := decodeSymbol op u log work entry
      if op.plus (u 10) 1 ≠ u 28 then .tail (address (start+314)) v else .tail (address (start+329)) v

structure DebitCode (code : List Insn) (start : Nat) : Prop where
  reload : ∀ op u, runSegment code op 2 (start+329) u =
    .read 4 (op.plus (u 16) 24) fun left =>
      let v := put u 5 (op.signed 32 left)
      if op.signed 32 left < u 7 then .tail (address (start+347)) v else .tail (address (start+331)) v
  commit : ∀ op u, runSegment code op 4 (start+331) u =
    let remain := op.subWord (u 17) (u 6)
    let bits := op.subWord (u 5) (u 7)
    let v := put (put u 17 remain) 5 bits
    .write 4 (op.plus (u 16) 24) (op.low bits) <|
      if remain ≠ 0 then .tail (address (start+263)) v else .tail (address (start+335)) v

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
