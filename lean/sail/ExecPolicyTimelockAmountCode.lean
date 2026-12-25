import ExecPolicyPairFetch

/-! Check the size and high bytes before decoding the signed amount.
  The loop consumes low bytes and the tail handles the sign separately. -/
namespace RegScript.RV64.SailProof.PolicyOp.Timelock

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def lowDigit (op : Alu) (w : Registers) (b : Nat) :=
  let mask := op.plus 0 255
  let x := op.mask mask b
  let shifted := op.left x (w 15%64)
  let t := put (put (put w 5 mask) 6 b) 16 (op.plus (w 16) (2^64-1))
  let t := put (put (put t 5 x) 5 shifted) 15 (op.plus (w 15) 8)
  put (put t 14 (op.join shifted (w 14))) 17 (op.plus (w 17) 1)

def lastDigit (op : Alu) (w : Registers) (b : Nat) :=
  let mask := op.plus 0 127
  let addr := op.plus (w 12) (w 15)
  let shift := op.left (w 15) 3
  let x := op.left (w 10) 56
  let signed := srai x 56
  let digit := op.mask mask b
  let shifted := op.left digit (shift%64)
  let t := put (put (put w 13 mask) 12 addr) 12 b
  let t := put (put (put t 15 shift) 10 x) 10 signed
  let t := put (put (put t 12 digit) 12 shifted) 12 (op.join shifted (w 14))
  put t 13 (op.ltU (op.signedKey signed) (op.signedKey 0))

def amountFlag (op : Alu) (w : Registers) :=
  let x := op.xor (w 12) (w 14)
  let y := op.ltU 0 x
  put (put (put w 14 x) 14 y) 14 (op.join (w 13) y)

structure AmountCode (code : List Insn) (policy : Nat) : Prop where
  width : ∀ op w, runSegment code op 3 (policy+111) w =
    .read 8 (op.plus (w 2) 24) fun n =>
      let t := put (put w 13 n) 10 (op.plus 0 5)
      if t 10 < n then .tail (address (policy+987)) t else .tail (address (policy+114)) t
  table : ∀ op w, runSegment code op 2 (policy+114) w =
    .read 8 (op.plus (w 8) 8) fun ptr =>
      let t := put w 11 ptr
      if w 13 = 0 then .tail (address (policy+677)) t else .tail (address (policy+116)) t
  high : ∀ op w, runSegment code op 5 (policy+116) w =
    .read 8 (op.plus (w 2) 16) fun p =>
      let stop := op.plus p (w 13)
      .read 1 (op.plus stop (2^64-1)) fun b =>
        let t := put (put (put (put w 12 p) 14 stop) 10 b) 15 (op.mask b 127)
        if t 15 = 0 then .tail (address (policy+765)) t else .tail (address (policy+121)) t
  count : ∀ op w, runSegment code op 2 (policy+121) w =
    let t := put w 14 (op.plus 0 1)
    if w 13 ≠ t 14 then .tail (address (policy+769)) t else .tail (address (policy+123)) t
  single : ∀ op w, runSegment code op 3 (policy+123) w =
    .tail (address (policy+787)) (put (put w 15 (op.plus 0 0)) 14 (op.plus 0 0))
  empty : ∀ op w, runSegment code op 2 (policy+677) w =
    .tail (address (policy+801)) (put w 12 (op.plus 0 0))
  lone : ∀ op w, runSegment code op 2 (policy+765) w =
    let t := put w 15 (op.plus 0 1)
    if w 13 = t 15 then .tail (address (policy+987)) t else .tail (address (policy+767)) t
  previous : ∀ op w, runSegment code op 2 (policy+767) w =
    .read 1 (op.plus (w 14) (2^64-2)) fun b =>
      let t := put w 14 (op.signed 8 b)
      if op.signedKey (t 14) ≥ op.signedKey 0 then .tail (address (policy+987)) t
      else .tail (address (policy+769)) t
  start : ∀ op w, runSegment code op 5 (policy+769) w =
    let t := put (put w 15 (op.plus 0 0)) 14 (op.plus 0 0)
    .tail (address (policy+783)) (put (put t 16 (op.plus (w 13) (2^64-1))) 17 (op.plus (w 12) 0))
  low : ∀ op w, runSegment code op 9 (policy+774) w =
    .read 1 (op.plus (w 17) 0) fun b =>
      let t := lowDigit op w b
      if t 16 = 0 then .tail (address (policy+786)) t else .tail (address (policy+783)) t
  test : ∀ w, runSegment code rv 1 (policy+783) w =
    if w 16 ≠ 0 then .tail (address (policy+774)) w else .tail (address (policy+784)) w
  offset : ∀ op w, runSegment code op 1 (policy+786) w =
    .tail (address (policy+787)) (put w 15 (op.plus (w 13) (2^64-1)))
  last : ∀ op w, runSegment code op 2 (policy+787) w =
    let t := put w 16 (op.plus (w 15) 1)
    if t 16 = w 13 then .tail (address (policy+791)) t else .tail (address (policy+789)) t
  sign : ∀ op w, runSegment code op 10 (policy+791) w =
    .read 1 (op.plus (op.plus (w 12) (w 15)) 0) fun b =>
      .tail (address (policy+801)) (lastDigit op w b)
  cap : ∀ op w, runSegment code op 4 (policy+801) w =
    let x := op.plus 0 (2^64-1)
    let t := put (put (put w 14 x) 14 (op.left x 63)) 10 (op.plus 0 0)
    if t 14 < w 12 then .tail (address (policy+988)) t else .tail (address (policy+805)) t
  limit : ∀ op w, runSegment code op 4 (policy+805) w =
    let t := amountFlag op w
    if t 14 = 0 then .tail (address (policy+988)) t else .tail (address (policy+809)) t
  negative : ∀ w, runSegment code rv 1 (policy+809) w =
    if w 13 = 0 then .tail (address (policy+811)) w else .tail (address (policy+810)) w
  negate : ∀ op w, runSegment code op 1 (policy+810) w =
    .tail (address (policy+811)) (put w 12 (op.minus 0 (w 12)))
  reject : ∀ op w, runSegment code op 1 (policy+811) w =
    if op.signedKey (w 12) < op.signedKey 0 then .tail (address (policy+987)) w
    else .tail (address (policy+812)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Timelock
