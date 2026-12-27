import SourceBankCode

/-! Both copies of circular indexing use the same arithmetic and
  distinct temporary registers. There are three length representations. The
  default bank has a separate length table. Declared banks
  use either a fixed width or a two-byte slot prefix. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def rowStart (loop : Bool) := if loop then 138 else 97

def metaRegs (loop : Bool) (op : Alu) (w : Registers) (offset first capacity stride : Nat) :=
  let t := put w (if loop then 16 else 15) offset
  let t := put t 17 (op.signed 32 first)
  put (put t 5 (op.signed 32 capacity)) 10 stride

def ringRegs (loop : Bool) (op : Alu) (w : Registers) :=
  let arena := if loop then 11 else 16
  let pos := if loop then 14 else 11
  let idx := if loop then 14 else 15
  let t := put w arena (op.plus (w arena) (w (if loop then 16 else 15)))
  let t := put t pos (op.addWord (t pos) (t 17))
  let tmp := if loop then 16 else 15
  let t := put t tmp (op.ltU (t pos) (t 5))
  let t := put t tmp (op.plus (t tmp) (2^64-1))
  let t := put t tmp (op.mask (t tmp) (t 5))
  put t idx (op.subWord (t pos) (t tmp))

def slotRegs (loop : Bool) (op : Alu) (w : Registers) :=
  let tmp := if loop then 16 else 11
  let t := put w tmp (op.mul (w (if loop then 14 else 15)) (w 10))
  let t := put t tmp (op.left (t tmp) 32)
  let t := put t tmp (op.right (t tmp) 32)
  put t 11 (op.plus (t (if loop then 11 else 16)) (t tmp))

def defaultRegs (loop : Bool) (op : Alu) (w : Registers) :=
  let idx := if loop then 14 else 15
  let t := put w idx (op.left (w idx) 32)
  let t := put t idx (op.right (t idx) 31)
  put t 14 (op.plus (t (if loop then 15 else 14)) (t idx))

structure SlotCode (code : List Insn) (source : Nat) : Prop where
  fields : ∀ loop op w, runSegment code op 4 (source+rowStart loop) w =
    .read 4 (op.plus (w 12) 0) fun offset =>
    .read 4 (op.plus (w 12) 8) fun first =>
    .read 4 (op.plus (w 12) 4) fun capacity =>
    .read 4 (op.plus (w 12) 20) fun stride =>
      .tail (address (source+rowStart loop+4)) (metaRegs loop op w offset first capacity stride)
  ring : ∀ loop op w, runSegment code op 6 (source+rowStart loop+4) w =
    .tail (address (source+rowStart loop+10)) (ringRegs loop op w)
  slot : ∀ loop op w, runSegment code op 5 (source+rowStart loop+10) w =
    let t := slotRegs loop op w
    if t (if loop then 15 else 14) = 0 then .tail (address (source+160)) t
    else .tail (address (source+rowStart loop+15)) t
  table : ∀ loop op w, runSegment code op 5 (source+rowStart loop+15) w =
    let t := defaultRegs loop op w
    .read 2 (op.plus (t 14) 0) fun len =>
      .tail (address (source+44)) (put t 10 len)
  fixed : ∀ op w, runSegment code op 3 (source+160) w =
    .read 4 (op.plus (w 12) 16) fun width =>
      let t := put (put w 12 (op.signed 32 width)) 14 (op.addWord (w 10) 0)
      if t 14 = t 12 then .tail (address (source+44)) t else .tail (address (source+163)) t
  variable_ : ∀ op w, runSegment code op 6 (source+163) w =
    .read 1 (op.plus (w 11) 1) fun hi =>
    .read 1 (op.plus (w 11) 0) fun lo =>
      let t := put (put w 10 hi) 12 lo
      let t := put t 10 (op.left (t 10) 8)
      let t := put t 10 (op.join (t 10) (t 12))
      .tail (address (source+44)) (put t 11 (op.plus (t 11) 2))
  write : ∀ op w, runSegment code op 4 (source+44) w =
    (.write 8 (op.plus (w 13) 0) (w 11) <|
    .write 8 (op.plus (w 13) 8) (w 10) <|
      dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 1)) (runSegment code op 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
