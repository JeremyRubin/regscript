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
  join : ByteCall code byte (ext+44) 17 (ext+503)
  joinMode : ∀ w, runSegment code rv 1 (ext+49) w =
    if w 19 = 0 then .tail (address (ext+80)) w else .tail (address (ext+50)) w
  joinSize : ∀ op w, runSegment code op 3 (ext+50) w =
    .read 1 (op.plus (w 2) 17) fun n =>
      .tail (address (ext+166)) (put (put w 10 n) 11 (op.mask n 127))
  trim : ByteCall code byte (ext+69) 1240 (ext+503)
  trimMode : ∀ op w, runSegment code op 2 (ext+74) w =
    .read 1 (op.plus (w 2) 1240) fun n =>
      let t := put w 10 (op.signed 8 n)
      if w 19 = 0 then .tail (address (ext+394)) t else .tail (address (ext+76)) t
  trimSize : ∀ op w, runSegment code op 4 (ext+76) w =
    let negative := op.ltU (op.signedKey (w 10)) (op.signedKey 0)
    let x := op.xor negative 1
    .tail (address (ext+166)) (put (put (put w 10 negative) 11 x) 11 (op.left x 1))
  path : ∀ w, runSegment code rv 1 (ext+164) w =
    if w 19 = 0 then .tail (address (ext+323)) w else .tail (address (ext+165)) w
  pathSize : ∀ op w, runSegment code op 1 (ext+165) w =
    .tail (address (ext+166)) (put w 11 (op.plus 0 2))
  tap : ∀ op w, runSegment code op 2 (ext+60) w =
    let t := put w 10 (op.plus 0 14)
    if t 10 < w 9 then .tail (address (ext+502)) t else .tail (address (ext+62)) t
  tapMode : ∀ w, runSegment code rv 1 (ext+62) w =
    if w 19 = 0 then .tail (address (ext+388)) w else .tail (address (ext+63)) w
  tapSize : ∀ op w, runSegment code op 2 (ext+63) w =
    .tail (address (ext+166)) (put w 11 (op.plus 0 3))
  tx : ByteCall code byte (ext+154) 1240 (ext+503)
  txField : ∀ op w, runSegment code op 3 (ext+159) w =
    .read 1 (op.plus (w 2) 1240) fun n =>
      let t := put (put w 13 n) 10 (op.plus 0 14)
      if t 10 ≥ n then .tail (address (ext+400)) t else .tail (address (ext+162)) t
  success : ∀ op w, runSegment code op 2 (ext+162) w =
    .tail (address (ext+503)) (put w 10 (op.plus 0 2))
  txMode : ∀ op w, runSegment code op 2 (ext+400) w =
    let t := put w 10 (op.plus (w 13) (2^64-6))
    if w 19 = 0 then .tail (address (ext+414)) t else .tail (address (ext+402)) t
  txSize : ∀ op w, runSegment code op 2 (ext+402) w =
    .tail (address (ext+166)) (put w 11 (op.ltU (w 10) 7))
  txFlag : ∀ op w, runSegment code op 1 (ext+414) w =
    .tail (address (ext+415)) (put w 14 (op.ltU (w 10) 7))

/-- Keep the wrapped subtraction abstract while choosing the scan or
execution arm. Both branches test the same intermediate word. -/
theorem Simple.txIndex {code : List Insn} (h : Simple code ext byte) (op : Alu)
    (w : Registers) (field : UInt8) (sel : w 13 = field.toNat)
    (test : op.ltU (op.plus field.toNat (2^64-6)) 7 = k) :
    ∃ delta, op.ltU delta 7 = k ∧
      runSegment code op 2 (ext+400) w =
        if w 19 = 0 then .tail (address (ext+414)) (put w 10 delta)
        else .tail (address (ext+402)) (put w 10 delta) := by
  refine ⟨op.plus field.toNat (2^64-6), test, ?_⟩
  rw [h.txMode, sel]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
