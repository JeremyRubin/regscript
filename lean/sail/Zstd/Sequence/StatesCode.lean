import Link.Image

/-! The first lookahead word supplies LL, OF and ML in that order.
    Each field uses two shifts to support a zero-width RLE table. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def alignedRegs (op : Alu) (w : Registers) :=
  let pad := op.subWord 0 (w 14)
  let t := put (put (put w 31 (op.subWord (w 15) (w 13))) 13 pad) 15 (op.plus 0 63)
  let t := put (put t 14 (op.plus (w 18) 24)) 25 (op.plus 0 64)
  let t := put t 13 (op.mask pad 7)
  put t 13 (op.left (w 16) (t 13 % 64))

def fieldRegs (op : Alu) (w : Registers) (high : Nat) :=
  let word := w high
  let width := w (high-1)
  let rest := op.subWord (w 15) width
  let t := put (put w (high+1) rest) (high-1) (op.left word (width % 64))
  let half := op.right word 1
  put (put t high half) high (op.right half (rest % 64))

def lastFieldRegs (op : Alu) (w : Registers) :=
  let rest := op.subWord (w 15) (w 10)
  let half := op.right (w 11) 1
  let t := put (put (put w 20 4096) 10 rest) 11 half
  put t 10 (op.right half (rest % 64))

structure StatesCode (code : List Insn) (start : Nat) : Prop where
  align : ∀ op w, runSegment code op 8 (start+913) w =
    .write 8 (op.plus (w 2) 16) (op.plus (w 18) 24)
      (.tail (address (start+921)) (alignedRegs op w))
  ll : ∀ op w, runSegment code op 5 (start+921) w =
    let t := fieldRegs op w 13
    .write 8 (op.plus (w 2) 72) (t 13) <| .tail (address (start+926)) t
  off : ∀ op w, runSegment code op 5 (start+926) w =
    let t := fieldRegs op w 12
    .write 8 (op.plus (w 2) 80) (t 12) <| .tail (address (start+931)) t
  ml : ∀ op w, runSegment code op 6 (start+931) w =
    let t := lastFieldRegs op w
    .write 8 (op.plus (w 2) 64) (t 10) <| .tail (address (start+958)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
