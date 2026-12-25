import SourceBankCode

/-! Circular indexing and three length representations. The
  default bank has a separate length table. Declared banks
  use either a fixed width or a two-byte slot prefix. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def metaRegs (op : Alu) (w : Registers) (offset first capacity stride : Nat) :=
  let t := put w 16 offset
  let t := put t 17 (op.signed 32 first)
  put (put t 5 (op.signed 32 capacity)) 10 stride

def ringRegs (op : Alu) (w : Registers) :=
  let t := put w 16 (op.plus (w 12) (w 16))
  let t := put t 11 (op.addWord (t 11) (t 17))
  let t := put t 12 (op.ltU (t 11) (t 5))
  let t := put t 12 (op.plus (t 12) (2^64-1))
  let t := put t 12 (op.mask (t 12) (t 5))
  put t 12 (op.subWord (t 11) (t 12))

def slotRegs (op : Alu) (w : Registers) :=
  let t := put w 11 (op.mul (w 12) (w 10))
  let t := put t 11 (op.left (t 11) 32)
  let t := put t 11 (op.right (t 11) 32)
  put t 11 (op.plus (t 16) (t 11))

def defaultRegs (op : Alu) (w : Registers) :=
  let t := put w 12 (op.left (w 12) 32)
  let t := put t 12 (op.right (t 12) 31)
  put t 12 (op.plus (t 15) (t 12))

structure SlotCode (code : List Insn) (source : Nat) : Prop where
  fields : ∀ op w, runSegment code op 4 (source+93) w =
    .read 4 (op.plus (w 14) 0) fun offset =>
    .read 4 (op.plus (w 14) 8) fun first =>
    .read 4 (op.plus (w 14) 4) fun capacity =>
    .read 4 (op.plus (w 14) 20) fun stride =>
      .tail (address (source+97)) (metaRegs op w offset first capacity stride)
  ring : ∀ op w, runSegment code op 6 (source+97) w =
    .tail (address (source+103)) (ringRegs op w)
  slot : ∀ op w, runSegment code op 5 (source+103) w =
    let t := slotRegs op w
    if t 15 = 0 then .tail (address (source+143)) t else .tail (address (source+108)) t
  table : ∀ op w, runSegment code op 5 (source+108) w =
    let t := defaultRegs op w
    .read 2 (op.plus (t 12) 0) fun len =>
      .tail (address (source+151)) (put t 10 len)
  fixed : ∀ op w, runSegment code op 3 (source+143) w =
    .read 4 (op.plus (w 14) 16) fun width =>
      let t := put (put w 12 (op.signed 32 width)) 14 (op.addWord (w 10) 0)
      if t 14 = t 12 then .tail (address (source+151)) t else .tail (address (source+146)) t
  variable_ : ∀ op w, runSegment code op 5 (source+146) w =
    .read 1 (op.plus (w 11) 1) fun hi =>
    .read 1 (op.plus (w 11) 0) fun lo =>
      let t := put (put w 10 hi) 12 lo
      let t := put t 10 (op.left (t 10) 8)
      let t := put t 10 (op.join (t 10) (t 12))
      .tail (address (source+151)) (put t 11 (op.plus (t 11) 2))
  write : ∀ op w, runSegment code op 4 (source+151) w =
    (.write 8 (op.plus (w 13) 0) (w 11) <|
    .write 8 (op.plus (w 13) 8) (w 10) <|
      dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 1)) (runSegment code op 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
