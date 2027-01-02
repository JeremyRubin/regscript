import WalkExtendedByte

/-! Instructions covering the operand lengths of JOIN, TRIM, LOADPATH,
TXGET and TAPBRANCH, including the unknown-field success marker. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

def trimCount (op : Alu) (n : Nat) :=
  let negative := op.ltU (op.signedKey (op.signed 8 n)) (op.signedKey 0)
  op.left (op.xor negative 1) 1

structure Simple (code : List Insn) (ext byte : Nat) : Prop where
  join : ByteCall code byte (ext+51) 17 (ext+530)
  joinMode : ∀ op w, runSegment code op 2 (ext+56) w =
    .read 1 (op.plus (w 2) 17) fun n =>
      if w 19 = 0 then .tail (address (ext+115)) (put w 10 n)
      else .tail (address (ext+58)) (put w 10 n)
  joinSize : ∀ op w, runSegment code op 2 (ext+58) w =
    .tail (address (ext+135)) (put w 11 (op.mask (w 10) 127))
  trim : ByteCall code byte (ext+66) 1240 (ext+530)
  trimMode : ∀ op w, runSegment code op 2 (ext+71) w =
    .read 1 (op.plus (w 2) 1240) fun n =>
      let t := put w 10 (op.signed 8 n)
      if w 19 = 0 then .tail (address (ext+436)) t else .tail (address (ext+73)) t
  trimSize : ∀ op w, runSegment code op 4 (ext+73) w =
    let negative := op.ltU (op.signedKey (w 10)) (op.signedKey 0)
    let x := op.xor negative 1
    .tail (address (ext+135)) (put (put (put w 10 negative) 11 x) 11 (op.left x 1))
  path : ∀ w, runSegment code rv 1 (ext+112) w =
    if w 19 = 0 then .tail (address (ext+333)) w else .tail (address (ext+113)) w
  pathSize : ∀ op w, runSegment code op 2 (ext+113) w =
    .tail (address (ext+135)) (put w 11 (op.plus 0 2))
  tap : ∀ op w, runSegment code op 2 (ext+131) w =
    let t := put w 10 (op.plus 0 14)
    if t 10 < w 9 then .tail (address (ext+529)) t else .tail (address (ext+133)) t
  tapMode : ∀ w, runSegment code rv 1 (ext+133) w =
    if w 19 = 0 then .tail (address (ext+430)) w else .tail (address (ext+134)) w
  tapSize : ∀ op w, runSegment code op 1 (ext+134) w =
    .tail (address (ext+135)) (put w 11 (op.plus 0 3))
  txField : ∀ op w, runSegment code op 3 (ext+46) w =
    let t := put (put w 20 (op.mask (w 12) 15)) 10 (op.plus 0 15)
    if t 20 ≠ t 10 then .tail (address (ext+77)) t else .tail (address (ext+49)) t
  success : ∀ op w, runSegment code op 2 (ext+49) w =
    .tail (address (ext+530)) (put w 10 (op.plus 0 2))
  txMode : ∀ op w, runSegment code op 2 (ext+77) w =
    let t := put w 10 (op.plus (w 20) (2^64-6))
    if w 19 = 0 then .tail (address (ext+81)) t else .tail (address (ext+79)) t
  txSize : ∀ op w, runSegment code op 2 (ext+79) w =
    .tail (address (ext+135)) (put w 11 (op.ltU (w 10) 7))

/-- Keep the wrapped subtraction abstract while choosing the scan or
execution arm. Both branches test the same intermediate word. -/
theorem Simple.txIndex {code : List Insn} (h : Simple code ext byte) (op : Alu)
    (w : Registers) (field : UInt8) (sel : w 20 = field.toNat)
    (test : op.ltU (op.plus field.toNat (2^64-6)) 7 = k) :
    ∃ delta, op.ltU delta 7 = k ∧
      runSegment code op 2 (ext+77) w =
        if w 19 = 0 then .tail (address (ext+81)) (put w 10 delta)
        else .tail (address (ext+79)) (put w 10 delta) := by
  refine ⟨op.plus field.toNat (2^64-6), test, ?_⟩
  rw [h.txMode, sel]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
