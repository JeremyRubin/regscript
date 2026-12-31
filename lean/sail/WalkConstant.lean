import WalkCompact
import WalkOrdinary

/-! Packed constants peek at the next byte. A leading 255 selects
  a CompactSize constant ID, otherwise the field is a literal length. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Constant

def peek (op : Alu) (w : Registers) (b : Nat) :=
  put (put (put w 5 (op.plus (w 5) (w 6))) 10 b) 11 (op.plus 0 255)

def literal (op : Alu) (w : Registers) :=
  put (put (put w 11 (op.plus (w 2) 40)) 8 (op.plus (w 12) 0)) 10 (op.plus (w 12) 0)

def length (op : Alu) (w : Registers) (len pos k : Nat) :=
  let t := put (put (put w 12 len) 13 pos) 11 k
  put t 12 (op.minus len pos)

def escape (op : Alu) (w : Registers) :=
  let t := put (put w 9 (op.plus (w 13) 0)) 16 (op.plus (w 16) 2)
  put (put t 11 (op.plus (w 2) 40)) 10 (op.plus (w 12) 0)

def reserved (op : Alu) (k : Nat) := op.addWord (op.xor (op.ltU k 7) 1) 1

def selector (op : Alu) (w : Registers) (k : Nat) :=
  put (put (put w 12 k) 10 (op.plus k (2^64-16))) 11 (op.plus 0 6)

def initialArgs (op : Alu) (w : Registers) :=
  put (put (put w 10 (op.plus (w 19) 0)) 11 (op.plus (w 9) 0)) 13 (op.plus (w 8) 0)

def identify (op : Alu) (w : Registers) (k : Nat) :=
  let t := put w 10 (op.ltU k 7)
  put (put t 10 (op.xor (op.ltU k 7) 1)) 10 (reserved op k)

structure Code (code : List Insn) (start compact : Nat) : Prop where
  empty : ∀ w, runSegment code rv 1 (start+87) w =
    if w 6 ≠ w 17 then .tail (address (start+259)) w else .tail (address (start+88)) w
  truncated : ∀ op w, runSegment code op 2 (start+88) w =
    .tail (address (start+160)) (put w 10 (op.plus 0 0))
  peek : ∀ op w, runSegment code op 4 (start+259) w =
    .read 1 (op.plus (op.plus (w 5) (w 6)) 0) fun b =>
      let t := Constant.peek op w b
      if b = op.plus 0 255 then .tail (address (start+340)) t else .tail (address (start+263)) t
  mode : ∀ w, runSegment code rv 1 (start+263) w =
    if w 8 = 0 then .tail (address (start+358)) w else .tail (address (start+264)) w
  literal : ∀ op w, runSegment code op 5 (start+264) w =
    runSegment code op 2 (start+267) (Constant.literal op w)
  count : Replay.callTarget code (start+267) = some (address compact)
  test : ∀ w, runSegment code rv 1 (start+269) w =
    if w 10 = 0 then .tail (address (start+144)) w else .tail (address (start+270)) w
  size : ∀ op w, runSegment code op 5 (start+270) w =
    .read 8 (op.plus (w 8) 8) fun len =>
    .read 8 (op.plus (w 8) 16) fun pos =>
    .read 8 (op.plus (w 2) 40) fun k =>
      let t := length op w len pos k
      if t 12 < k then .tail (address (start+63)) t else .tail (address (start+275)) t
  tail : ∀ op w, runSegment code op 2 (start+275) w =
    .tail (address (start+459)) (put w 10 (op.plus (w 8) 0))
  escape : ∀ op w, runSegment code op 7 (start+340) w =
    .write 8 (op.plus (w 12) 16) (op.plus (w 16) 2)
      (runSegment code op 2 (start+345) (Constant.escape op w))
  id : Replay.callTarget code (start+345) = some (address compact)
  valid : ∀ w, runSegment code rv 1 (start+347) w =
    if w 10 = 0 then .tail (address (start+144)) w else .tail (address (start+348)) w
  classify : ∀ op w, runSegment code op 4 (start+348) w =
    .read 8 (op.plus (w 2) 40) fun k =>
      let t := selector op w k
      if op.plus 0 6 < op.plus k (2^64-16) then .tail (address (start+412)) t else .tail (address (start+352)) t
  standard : ∀ op w, runSegment code op 4 (start+412) w =
    let t := identify op w (w 12)
    if w 8 ≠ 0 then .tail (address (start+144)) t else .tail (address (start+416)) t
  initial : ∀ op w, runSegment code op 5 (start+352) w =
    runSegment code op 2 (start+355) (initialArgs op w)
  call : Replay.callTarget code (start+355) = some (address (start+5968))
  modeTest : ∀ w, runSegment code rv 1 (start+5968) w =
    if w 13 = 0 then .tail (address (start+5971)) w else .tail (address (start+5969)) w
  scanned : ∀ op w, runSegment code op 2 (start+5969) w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 1)) (runSegment code op 0)
  aligned : address (start+357) < 2^64
  back : ∀ w, runSegment code rv 1 (start+357) w = .tail (address (start+144)) w
  fail : ∀ op w, runSegment code op 2 (start+63) w =
    .tail (address (start+144)) (put w 10 (op.plus 0 0))

structure Reader (text : List Nat) (start compact take : Nat) : Prop where
  code : Code (loadLinked text 0) start compact
  leaf : Link.Leaf text compact rsCompactBytes
  tail : TailTake text start take

variable {domain : Nat → Prop} {v w : Registers} {pc p len start compact take fuel k : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs rest : List UInt8}

theorem Reader.reject (r : Reader text start compact take)
    (hit : Link.AtPC text domain s fuel (start+144) w a)
    (frame : Frame domain v pc w a) (same : Outside v a m) (zero : w 10 = 0) :
    OperandStep text domain s v pc p len m none := by
  have result := r.tail.exit_.packed hit frame
  rw [zero] at result
  exact ⟨_, same, result⟩

theorem literal_frame (read : VM.readCompact bs = some (k,rest))
    (scan : OperandStep text domain s v pc p len m (Wire.fixed k rest)) :
    OperandStep text domain s v pc p len m (Wire.fixed (Wire.compactWidth k+k) bs) := by
  obtain ⟨pre, width, eq⟩ := Wire.compact_prefix _ _ _ read
  rw [fixed_span] at scan ⊢
  rw [eq, ← width, List.length_append, ← List.drop_drop, List.drop_left]
  split at scan
  · rw [if_pos (by omega)]; exact scan
  rw [if_neg (by omega)]; exact scan

def idFrame (k : Nat) (rest : List UInt8) : Wire.Frame :=
  if 16 ≤ k ∧ k ≤ 22 then .op [255,k.toUInt8] rest
  else if k > 6 then .success else .op [255,k.toUInt8] rest

def activeFrame : List UInt8 → Option Wire.Frame
  | 255::bs => (VM.readCompact bs).map fun (k,rest) => idFrame k rest
  | bs => ReleaseConstantFields.frame bs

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
