import ExecPolicyUnpackHelpers

/-! Linked script number encoding. The loop writes magnitude bytes
  until shifting yields zero. A following sign test decides whether
  to add a byte or update the high bit of the last one. -/
namespace RegScript.RV64.SailProof.PolicyOp.ScriptEncode

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open VM.CPolicyEncode

def initial (op : Alu) (w : Registers) :=
  let mask := srai (w 11) 63
  let flipped := op.xor (w 11) mask
  let t := put (put w 12 (op.plus (w 10) 0)) 10 (op.plus 0 0)
  put (put (put t 13 mask) 14 flipped) 13 (op.minus flipped mask)

def next (op : Alu) (w : Registers) :=
  let t := put w 14 (op.plus (w 12) (w 10))
  put (put t 13 (op.right (w 13) 8)) 10 (op.plus (w 10) 1)

def finish (code : List Insn) (op : Alu) (w : Registers) :=
  dispatch code.length (jalrTarget (w 1) 0) w (runSegment code op 0)

structure Code (code : List Insn) (site : Nat) : Prop where
  zero : ∀ w, runSegment code rv 1 site w =
    if w 11 = 0 then .tail (address (site+16)) w else .tail (address (site+1)) w
  start : ∀ op w, runSegment code op 5 (site+1) w =
    .tail (address (site+6)) (initial op w)
  loop : ∀ op w, runSegment code op 5 (site+6) w =
    let t := next op w
    .write 1 (op.plus (op.plus (w 12) (w 10)) 0) (op.byte (w 13))
      (if t 13 ≠ 0 then .tail (address (site+6)) t else .tail (address (site+11)) t)
  sign : ∀ op w, runSegment code op 3 (site+11) w =
    let p := op.plus (w 12) (w 10)
    .read 1 (op.plus p (2^64-1)) fun b =>
      let t := put (put w 12 p) 13 (op.signed 8 b)
      if op.signedKey (t 13) < op.signedKey 0 then .tail (address (site+18)) t
      else .tail (address (site+14)) t
  negative : ∀ op w, runSegment code op 1 (site+14) w =
    if op.signedKey (w 11) < op.signedKey 0 then .tail (address (site+23)) w
    else .tail (address (site+15)) w
  done : ∀ op w, runSegment code op 1 (site+15) w = finish code op w
  empty : ∀ op w, runSegment code op 2 (site+16) w =
    finish code op (put w 10 (op.plus 0 0))
  extend : ∀ op w, runSegment code op 5 (site+18) w =
    let bit := op.right (w 11) 63
    let t := put (put (put w 11 bit) 11 (op.left bit 7)) 10 (op.plus (w 10) 1)
    .write 1 (op.plus (w 12) 0) (op.byte (t 11)) (finish code op t)
  patch : ∀ op w, runSegment code op 4 (site+23) w =
    let ptr := op.plus (w 12) (2^64-1)
    .read 1 ptr fun b =>
      let t := put (put w 11 b) 11 (op.join b 128)
      .write 1 ptr (op.byte (t 11)) (finish code op t)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ScriptEncode
