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
  join : ByteCall code byte (ext+44) 17 (ext+518)
  joinMode : ∀ op w, runSegment code op 2 (ext+49) w =
    .read 1 (op.plus (w 2) 17) fun n =>
      if w 19 = 0 then .tail (address (ext+80)) (put w 10 n)
      else .tail (address (ext+51)) (put w 10 n)
  joinSize : ∀ op w, runSegment code op 2 (ext+51) w =
    .tail (address (ext+147)) (put w 11 (op.mask (w 10) 127))
  trim : ByteCall code byte (ext+69) 1240 (ext+518)
  trimMode : ∀ op w, runSegment code op 2 (ext+74) w =
    .read 1 (op.plus (w 2) 1240) fun n =>
      let t := put w 10 (op.signed 8 n)
      if w 19 = 0 then .tail (address (ext+409)) t else .tail (address (ext+76)) t
  trimSize : ∀ op w, runSegment code op 4 (ext+76) w =
    let negative := op.ltU (op.signedKey (w 10)) (op.signedKey 0)
    let x := op.xor negative 1
    .tail (address (ext+147)) (put (put (put w 10 negative) 11 x) 11 (op.left x 1))
  path : ∀ w, runSegment code rv 1 (ext+145) w =
    if w 19 = 0 then .tail (address (ext+338)) w else .tail (address (ext+146)) w
  pathSize : ∀ op w, runSegment code op 1 (ext+146) w =
    .tail (address (ext+147)) (put w 11 (op.plus 0 2))
  tap : ∀ op w, runSegment code op 2 (ext+60) w =
    let t := put w 10 (op.plus 0 14)
    if t 10 < w 9 then .tail (address (ext+517)) t else .tail (address (ext+62)) t
  tapMode : ∀ w, runSegment code rv 1 (ext+62) w =
    if w 19 = 0 then .tail (address (ext+403)) w else .tail (address (ext+63)) w
  tapSize : ∀ op w, runSegment code op 2 (ext+63) w =
    .tail (address (ext+147)) (put w 11 (op.plus 0 3))
  tx : ByteCall code byte (ext+135) 1240 (ext+518)
  txField : ∀ op w, runSegment code op 3 (ext+140) w =
    .read 1 (op.plus (w 2) 1240) fun n =>
      let t := put (put w 13 n) 10 (op.plus 0 14)
      if t 10 ≥ n then .tail (address (ext+415)) t else .tail (address (ext+143)) t
  success : ∀ op w, runSegment code op 2 (ext+143) w =
    .tail (address (ext+518)) (put w 10 (op.plus 0 2))
  txMode : ∀ op w, runSegment code op 2 (ext+415) w =
    let t := put w 10 (op.plus (w 13) (2^64-6))
    if w 19 = 0 then .tail (address (ext+429)) t else .tail (address (ext+417)) t
  txSize : ∀ op w, runSegment code op 2 (ext+417) w =
    .tail (address (ext+147)) (put w 11 (op.ltU (w 10) 7))
  txFlag : ∀ op w, runSegment code op 1 (ext+429) w =
    .tail (address (ext+430)) (put w 14 (op.ltU (w 10) 7))

/-- Keep the wrapped subtraction abstract while choosing the scan or
execution arm. Both branches test the same intermediate word. -/
theorem Simple.txIndex {code : List Insn} (h : Simple code ext byte) (op : Alu)
    (w : Registers) (field : UInt8) (sel : w 13 = field.toNat)
    (test : op.ltU (op.plus field.toNat (2^64-6)) 7 = k) :
    ∃ delta, op.ltU delta 7 = k ∧
      runSegment code op 2 (ext+415) w =
        if w 19 = 0 then .tail (address (ext+429)) (put w 10 delta)
        else .tail (address (ext+417)) (put w 10 delta) := by
  refine ⟨op.plus field.toNat (2^64-6), test, ?_⟩
  rw [h.txMode, sel]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
