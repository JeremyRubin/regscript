import ExecPolicyTimelockContext

/-! The absolute checks read lock time with LWU. The two relative
  checks share the signed version and sequence loads, the clock-bit
  comparison and the final low-16-bit delay comparison. -/
namespace RegScript.RV64.SailProof.PolicyOp.Timelock

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def startSequence (op : Alu) (w : Registers) (seq : Nat) :=
  put (put (put w 13 (op.signed 32 seq)) 14 (op.plus 0 27)) 10 (op.plus 0 0)

def startRelative (op : Alu) (w : Registers) (version : Nat) :=
  put (put (put w 11 (op.signed 32 version)) 14 (op.plus 0 2)) 10 (op.plus 0 0)

def testClock (op : Alu) (w : Registers) :=
  let k := op.plus (w 18) (2^64-29)
  let t := put (put (put w 18 k) 10 (2^22)) 11 (op.ltU k 1)
  let bit := op.mask (w 13) (2^22)
  put (put t 10 bit) 10 (op.ltU bit 1)

def testRelative (op : Alu) (w : Registers) :=
  let x := op.left (w 13) 48
  let y := op.right x 48
  let low := op.ltU y (w 12)
  put (put (put (put w 13 x) 13 y) 10 low) 10 (op.xor low 1)

def testHeight (op : Alu) (w : Registers) (lock : Nat) :=
  let t := put (put (put w 10 lock) 11 499998720) 11 (op.plus 499998720 1280)
  let height := op.ltU lock (op.plus 499998720 1280)
  let low := op.ltU lock (w 12)
  let t := put (put (put t 11 height) 10 low) 10 (op.xor low 1)
  put t 10 (op.mask height (op.xor low 1))

def testTime (op : Alu) (w : Registers) (lock : Nat) :=
  let low := op.ltU lock (w 12)
  put (put (put w 10 lock) 10 low) 10 (op.xor low 1)

structure CheckCode (code : List Insn) (policy : Nat) : Prop where
  sequence : ∀ op w, runSegment code op 4 (policy+669) w =
    .read 4 (op.plus (w 11) 16) fun seq =>
      let t := startSequence op w seq
      if op.signedKey (op.plus 0 27) < op.signedKey (w 18) then .tail (address (policy+712)) t
      else .tail (address (policy+673)) t
  height : ∀ op w, runSegment code op 2 (policy+673) w =
    let t := put w 14 (op.plus 0 17)
    if w 18 = (op.plus 0 17) then .tail (address (policy+870)) t else .tail (address (policy+675)) t
  blocks : ∀ op w, runSegment code op 2 (policy+675) w =
    let t := put w 14 (op.plus 0 18)
    if w 18 = (op.plus 0 18) then .tail (address (policy+716)) t else .tail (address (policy+677)) t
  time : ∀ op w, runSegment code op 2 (policy+712) w =
    let t := put w 14 (op.plus 0 28)
    if w 18 = (op.plus 0 28) then .tail (address (policy+880)) t else .tail (address (policy+714)) t
  intervals : ∀ op w, runSegment code op 2 (policy+714) w =
    let t := put w 14 (op.plus 0 29)
    if w 18 ≠ (op.plus 0 29) then .tail (address (policy+855)) t else .tail (address (policy+716)) t
  version : ∀ op w, runSegment code op 4 (policy+716) w =
    .read 4 (op.plus (w 11) 8) fun version =>
      let t := startRelative op w version
      if op.signed 32 version < op.plus 0 2 then .tail (address (policy+855)) t
      else .tail (address (policy+720)) t
  disabled : ∀ op w, runSegment code op 1 (policy+720) w =
    if op.signedKey (w 13) < op.signedKey 0 then .tail (address (policy+855)) w
    else .tail (address (policy+721)) w
  clock : ∀ op w, runSegment code op 6 (policy+721) w =
    let t := testClock op w
    if t 11 = t 10 then .tail (address (policy+854)) t else .tail (address (policy+727)) t
  relative : ∀ op w, runSegment code op 5 (policy+727) w =
    .tail (address (policy+855)) (testRelative op w)
  finalHeight : ∀ op w, runSegment code op 2 (policy+870) w =
    let t := put w 10 (op.plus 0 (2^64-1))
    if w 13 = op.plus 0 (2^64-1) then .tail (address (policy+854)) t else .tail (address (policy+872)) t
  absoluteHeight : ∀ op w, runSegment code op 8 (policy+872) w =
    .read 4 (op.plus (w 11) 12) fun lock =>
      .tail (address (policy+855)) (testHeight op w lock)
  threshold : ∀ op w, runSegment code op 4 (policy+880) w =
    let t := put (put (put w 10 499998720) 14 (op.plus 499998720 1280)) 10 (op.plus 0 0)
    if w 12 < (op.plus 499998720 1280) then .tail (address (policy+855)) t else .tail (address (policy+884)) t
  finalTime : ∀ op w, runSegment code op 2 (policy+884) w =
    let t := put w 14 (op.plus 0 (2^64-1))
    if w 13 = op.plus 0 (2^64-1) then .tail (address (policy+855)) t else .tail (address (policy+886)) t
  absoluteTime : ∀ op w, runSegment code op 4 (policy+886) w =
    .read 4 (op.plus (w 11) 12) fun lock =>
      .tail (address (policy+855)) (testTime op w lock)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Timelock
