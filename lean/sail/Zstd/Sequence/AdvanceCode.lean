import Link.Image
import RegScript.RV.Transfer

/-! The resident advance helper updates Output.pos before testing
    the callback pointer. The return site restores the bit cursor
    and decides whether another sequence remains. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def advanceRegs (op : Alu) (w : Registers) (pos callback : Nat) :=
  let t := put (put w 12 (op.signed 32 pos)) 6 callback
  put t 11 (op.addWord (t 12) (w 11))

def advanceNext (op : Alu) (w : Registers) (left : Nat) :=
  let t := put w 27 (op.subWord (w 27) (w 21))
  put (put t 31 left) 15 (op.plus 0 63)

structure AdvanceCode (code : List Insn) (start callee : Nat) : Prop where
  call : Replay.callTarget code (start+952) = some (address callee)
  update : ∀ op w, runSegment code op 5 callee w =
    .read 4 (op.plus (w 10) 8) fun pos =>
    .read 8 (op.plus (w 10) 160) fun callback =>
      let t := advanceRegs op w pos callback
      .write 4 (op.plus (w 10) 8) (op.low (t 11)) <|
      if callback = 0 then .tail (address (callee+18)) t else .tail (address (callee+5)) t
  ret : ∀ op w, runSegment code op 1 (callee+18) w =
    dispatch code.length (jalrTarget (w 1) 0) w (runSegment code op 0)
  next : ∀ op w, runSegment code op 4 (start+954) w =
    .read 8 (op.plus (w 2) 40) fun left =>
      let t := advanceNext op w left
      if w 26 = 0 then .tail (address (start+1480)) t else .tail (address (start+958)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
