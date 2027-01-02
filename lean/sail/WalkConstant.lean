import WalkCompact
import WalkOrdinary

/-! Family 2 carries a CompactSize literal or an immediate marker. The
  packed SPECSTR IDs use row 3 of the family d selector. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Constant

def peek (op : Alu) (w : Registers) (b : Nat) :=
  put (put (put w 5 (op.plus (w 5) (w 6))) 11 b) 15 (op.plus 0 255)

def reserved (op : Alu) (k : Nat) := op.addWord (op.xor (op.ltU k 7) 1) 1

def specId (op : Alu) (n : Nat) :=
  op.join (op.mask (op.left n 1) 16) (op.mask n 7)

def selector (op : Alu) (w : Registers) :=
  let low := op.mask (w 11) 7
  let bit := op.left (w 11) 1
  let t := put (put (put w 12 low) 11 bit) 11 (op.mask bit 16)
  let id := specId op (w 11)
  put (put (put t 12 id) 11 (op.plus id (2^64-16))) 15 (op.plus 0 6)

def initialArgs (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 13) 0)) 13 (op.plus (w 8) 0)

def identify (op : Alu) (w : Registers) (k : Nat) :=
  let t := put w 10 (op.ltU k 7)
  put (put t 10 (op.xor (op.ltU k 7) 1)) 10 (reserved op k)

structure Code (code : List Insn) (start : Nat) : Prop where
  empty : ∀ w, runSegment code rv 1 (start+89) w =
    if w 6 = w 7 then .tail (address (start+213)) w else .tail (address (start+90)) w
  truncated : ∀ op w, runSegment code op 2 (start+213) w =
    .tail (address (start+170)) (put w 10 (op.plus 0 0))
  peek : ∀ op w, runSegment code op 4 (start+90) w =
    .read 1 (op.plus (op.plus (w 5) (w 6)) 0) fun b =>
      let t := Constant.peek op w b
      if b = op.plus 0 255 then .tail (address (start+170)) t else .tail (address (start+94)) t
  mode : ∀ w, runSegment code rv 1 (start+94) w =
    if w 8 = 0 then .tail (address (start+412)) w else .tail (address (start+95)) w
  classify : ∀ op w, runSegment code op 7 (start+364) w =
    let t := selector op w
    if t 15 < t 11 then .tail (address (start+434)) t else .tail (address (start+371)) t
  standard : ∀ op w, runSegment code op 4 (start+434) w =
    let t := identify op w (w 12)
    if w 8 ≠ 0 then .tail (address (start+154)) t else .tail (address (start+438)) t
  initial : ∀ op w, runSegment code op 4 (start+371) w =
    runSegment code op 2 (start+373) (initialArgs op w)
  call : Replay.callTarget code (start+373) = some (address (start+6486))
  modeTest : ∀ w, runSegment code rv 1 (start+6486) w =
    if w 13 = 0 then .tail (address (start+6489)) w else .tail (address (start+6487)) w
  scanned : ∀ op w, runSegment code op 2 (start+6487) w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 1)) (runSegment code op 0)
  aligned : address (start+375) < 2^64
  back : ∀ w, runSegment code rv 1 (start+375) w = .tail (address (start+154)) w

structure Reader (text : List Nat) (start compact take : Nat) : Prop where
  code : Code (loadLinked text 0) start
  leaf : Link.Leaf text compact rsCompactBytes
  tail : TailTake text start take

variable {domain : Nat → Prop} {v w : Registers} {pc p len start compact take fuel k : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs rest : List UInt8}

theorem Reader.reject (r : Reader text start compact take)
    (hit : Link.AtPC text domain s fuel (start+154) w a)
    (frame : Frame domain v pc w a) (same : Outside v a m) (zero : w 10 = 0) :
    OperandStep text domain s v pc p len m none := by
  have result := r.tail.exit_.packed hit frame
  rw [zero] at result
  exact ⟨_, same, result⟩

def activeFrame (bs : List UInt8) : Option Wire.Frame :=
  if bs.headD 0 = 255 then some .success else ReleaseConstantFields.frame bs

theorem reserved_id (k : Nat) : reserved rv k = if k > 6 then 2 else 1 := by
  change addw (sltu k 7 ^^^ 1) 1 = _
  unfold sltu
  by_cases small : k < 7
  · rw [if_pos small, if_neg (by omega)]; rfl
  rw [if_neg small, if_pos (by omega)]; rfl

end Constant

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
