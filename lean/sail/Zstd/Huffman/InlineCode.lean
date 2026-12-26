import Link.Image
import Link.Effects

/-! Resident Huffman decoding reloads the frame on every symbol. A
    group writes at most five bytes before checking its bit budget. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit.Inline

noncomputable section

def choose (op : Alu) (u : Registers) :=
  put (put u 5 (op.plus 0 5)) 17 (op.plus (u 14) 0)

def align (op : Alu) (u : Registers) :=
  let neg := op.subWord 0 (u 16)
  let shift := op.mask neg 7
  let v := put (put (put u 5 (op.plus 0 0)) 16 neg) 16 shift
  let v := put v 16 (op.left (u 6) (shift % 64))
  let prior := op.plus (u 17) (2^64-1)
  let high := op.left prior 32
  let offset := op.right high 32
  let last := op.plus (u 11) offset
  let v := put (put (put v 6 prior) 6 high) 6 offset
  put (put v 6 last) 6 (op.plus last 1)

def codeAddress (op : Alu) (u : Registers) (log work : Nat) :=
  let shift := op.subWord (u 25) (op.signed 32 log)
  let index := op.right (u 16) (shift % 64)
  op.plus (op.plus (op.plus work (u 20)) (op.left index 1)) 1024

def decodeSymbol (op : Alu) (u : Registers) (log work entry : Nat) :=
  let v := put (put u 7 (op.signed 32 log)) 28 work
  let shift := op.subWord (u 25) (op.signed 32 log)
  let base := op.plus work (u 20)
  let v := put (put v 7 shift) 28 base
  let index := op.right (u 16) (shift % 64)
  let v := put (put v 7 index) 7 (op.left index 1)
  let v := put (put v 7 (op.plus base (op.left index 1))) 7 entry
  let v := put (put v 28 (op.right entry 8)) 29 (op.mask entry 255)
  let v := put (put v 11 (op.plus (u 11) 1)) 16 (op.left (u 16) (entry % 64))
  put v 5 (op.addWord (u 5) (op.mask entry 255))

structure ChunkCode (code : List Insn) (start : Nat) : Prop where
  choose : ∀ op u, runSegment code op 3 (start+1309) u =
    let v := Inline.choose op u
    if u 14 < op.plus 0 5 then .tail (address (start+1313)) v else .tail (address (start+1312)) v
  cap : ∀ op u, runSegment code op 1 (start+1312) u =
    .tail (address (start+1313)) (put u 17 (op.plus 0 5))
  align : ∀ op u, runSegment code op 9 (start+1313) u =
    .tail (address (start+1322)) (Inline.align op u)

structure SymbolCode (code : List Insn) (start : Nat) : Prop where
  symbol : ∀ op u, runSegment code op 15 (start+1322) u =
    .read 4 (op.plus (u 15) 8) fun log =>
    .read 8 (op.plus (u 15) 0) fun work =>
    .read 2 (codeAddress op u log work) fun entry =>
    .write 1 (op.plus (u 11) 0) (op.byte (op.right entry 8)) <|
      let v := decodeSymbol op u log work entry
      if op.plus (u 11) 1 ≠ u 6 then .tail (address (start+1322)) v else .tail (address (start+1337)) v

structure DebitCode (code : List Insn) (start : Nat) : Prop where
  reload : ∀ op u, runSegment code op 2 (start+1337) u =
    .read 4 (op.plus (u 13) 8) fun left =>
      let v := put u 16 (op.signed 32 left)
      if op.signed 32 left < u 5 then .tail (address (start+502)) v else .tail (address (start+1339)) v
  commit : ∀ op u, runSegment code op 4 (start+1339) u =
    let remain := op.subWord (u 14) (u 17)
    let bits := op.subWord (u 16) (u 5)
    let v := put (put u 14 remain) 16 bits
    .write 4 (op.plus (u 13) 8) (op.low bits) <|
      if remain ≠ 0 then .tail (address (start+1271)) v else .tail (address (start+1343)) v

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit.Inline
