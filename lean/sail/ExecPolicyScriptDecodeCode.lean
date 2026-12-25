import ExecPolicyUnpackHelpers

/-! The signed-magnitude reader checks the ninth byte separately,
  then shifts at most eight low bytes into the accumulator. -/
namespace RegScript.RV64.SailProof.PolicyOp.ScriptDecode

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def setup (op : Alu) (w : Registers) :=
  let r := put (put w 15 (op.plus 0 0)) 14 (op.ltU (op.signedKey (w 14)) (op.signedKey 0))
  let r := put (put r 11 (op.plus (w 11) (2^64-1))) 16 (op.plus (w 10) (w 13))
  put r 13 (op.plus 0 0)

def digit (op : Alu) (w : Registers) (b : Nat) :=
  let r := put (put (put w 5 b) 10 (op.plus (w 10) 1)) 11 (op.plus (w 11) (2^64-1))
  let x := op.mask (w 17) b
  let y := op.left x (w 15 % 64)
  let r := put (put r 17 x) 17 y
  put (put r 13 (op.join y (w 13))) 15 (op.plus (w 15) 8)

def flag (op : Alu) (w : Registers) :=
  let x := op.xor (w 13) (w 11)
  let y := op.ltU 0 x
  let z := op.join y (w 14)
  put (put (put (put w 11 x) 11 y) 11 z) 11 (op.mask z 1)

def reject (code : List Insn) (site : Nat) : Prop :=
  ∀ op w, runSegment code op 2 site w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 0)) (runSegment code op 0)

structure Code (code : List Insn) (site : Nat) : Prop where
  length : ∀ op w, runSegment code op 2 site w =
    let t := put w 13 (op.plus 0 9)
    if t 13 ≥ w 11 then .tail (address (site+4)) t else .tail (address (site+2)) t
  long : reject code (site+2)
  empty : ∀ op w, runSegment code op 2 (site+4) w =
    let t := put w 13 (op.plus (w 11) 0)
    if w 11 = 0 then .tail (address (site+36)) t else .tail (address (site+6)) t
  nine : ∀ op w, runSegment code op 2 (site+6) w =
    let t := put w 14 (op.plus 0 9)
    if w 13 ≠ t 14 then .tail (address (site+13)) t else .tail (address (site+8)) t
  high : ∀ op w, runSegment code op 3 (site+8) w =
    .read 1 (op.plus (w 10) 8) fun b =>
      let t := put (put w 14 b) 14 (op.mask b 127)
      if t 14 = 0 then .tail (address (site+13)) t else .tail (address (site+11)) t
  invalid : reject code (site+11)
  sign : ∀ op w, runSegment code op 4 (site+13) w =
    let endPtr := op.plus (w 10) (w 11)
    .read 1 (op.plus endPtr (2^64-1)) fun b =>
      let t := put (put (put w 14 endPtr) 14 (op.signed 8 b)) 15 (op.plus 0 8)
      if w 13 < t 15 then .tail (address (site+18)) t else .tail (address (site+17)) t
  cap : ∀ op w, runSegment code op 1 (site+17) w =
    .tail (address (site+18)) (put w 13 (op.plus 0 8))
  init : ∀ op w, runSegment code op 6 (site+18) w =
    .tail (address (site+33)) (setup op w)
  full : ∀ op w, runSegment code op 1 (site+24) w =
    .tail (address (site+25)) (put w 17 (op.plus 0 255))
  next : ∀ op w, runSegment code op 8 (site+25) w =
    .read 1 (op.plus (w 10) 0) fun b =>
      let t := digit op w b
      if t 10 = w 16 then .tail (address (site+37)) t else .tail (address (site+33)) t
  test : ∀ w, runSegment code rv 1 (site+33) w =
    if w 11 ≠ 0 then .tail (address (site+24)) w else .tail (address (site+34)) w
  top : ∀ op w, runSegment code op 2 (site+34) w =
    .tail (address (site+25)) (put w 17 (op.plus 0 127))
  zero : ∀ op w, runSegment code op 1 (site+36) w =
    .tail (address (site+37)) (put w 14 (op.plus 0 0))
  limit : ∀ op w, runSegment code op 4 (site+37) w =
    let x := op.plus 0 (2^64-1)
    let t := put (put (put w 11 x) 11 (op.left x 63)) 10 (op.plus 0 0)
    if t 11 < w 13 then .tail (address (site+50)) t else .tail (address (site+41)) t
  fits : ∀ op w, runSegment code op 5 (site+41) w =
    let t := flag op w
    if t 11 = 0 then .tail (address (site+50)) t else .tail (address (site+46)) t
  negative : ∀ w, runSegment code rv 1 (site+46) w =
    if w 14 = 0 then .tail (address (site+48)) w else .tail (address (site+47)) w
  negate : ∀ op w, runSegment code op 1 (site+47) w =
    .tail (address (site+48)) (put w 13 (op.minus 0 (w 13)))
  store : ∀ op w, runSegment code op 2 (site+48) w =
    .write 8 (op.plus (w 12) 0) (w 13) (.tail (address (site+50)) (put w 10 (op.plus 0 1)))
  ret : ∀ w, runSegment code rv 1 (site+50) w =
    dispatch code.length (jalrTarget (w 1) 0) w (runSegment code rv 0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ScriptDecode
