import RegScript.RV.Transfer
import ZstdFseCode

/-! The accepted header commits the log, reserves the high nibble for
  the next read and clears the local frequency table. Four masks are
  constructed once on the return path from memset. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

def setupRegs (op : Alu) (w : Registers) :=
  let t := put (put (put w 21 (op.plus (w 21) 1)) 9 (op.plus (w 9) (2^64-1)))
    18 (op.right (w 16) 4)
  let t := put (put t 12 (op.plus 0 32)) 19 (op.leftWord (op.plus 0 32) (w 15))
  let base := op.plus (w 2) 14
  let t := put (put (put t 22 (op.plus (w 10) 0)) 10 base) 12 (op.plus 0 106)
  let t := put (put (put t 20 base) 23 (op.plus (w 11) 0)) 11 (op.plus 0 0)
  put t 24 (op.plus (w 14) 0)

def maskRegs (op : Alu) (w : Registers) :=
  let t := put (put (put w 15 (op.plus (w 24) 0)) 12 (op.plus (w 22) 0)) 10 (op.plus (w 23) 0)
  let t := put (put (put t 14 (op.plus 0 0)) 13 (op.plus 0 0)) 30 (op.plus 0 4)
  let t := put (put t 16 (op.plus 0 2)) 17 (op.plus 0 (2^64-1))
  let t := put (put t 5 (op.plus 0 1)) 6 (op.plus 0 3)
  let t := put (put (put (put t 11 0x55555000) 28 0x33333000) 29 0x0f0f1000) 31 0x01010000
  let t := put (put t 7 (op.plus 0x55555000 0x555)) 28 (op.plus 0x33333000 0x333)
  put (put t 29 (op.plus 0x0f0f1000 (2^64-0xf1))) 31 (op.plus 0x01010000 0x101)

structure InitCode (code : List Insn) (start : Nat) : Prop where
  setup : ∀ op w, runSegment code op 13 (start+35) w =
    .write 4 (op.plus (w 12) 0) (op.low (w 8))
      (.tail (address (start+48)) (setupRegs op w))
  clear : Replay.callTarget code (start+48) = some (address 49153)
  masks : ∀ op w, runSegment code op 18 (start+50) w =
    .tail (address (start+68)) (maskRegs op w)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
