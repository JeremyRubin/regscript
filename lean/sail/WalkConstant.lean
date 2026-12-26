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
  put (put (put w 5 (op.plus (w 5) (w 6))) 10 b) 14 (op.plus 0 255)

def literal (op : Alu) (w : Registers) :=
  put (put (put w 11 (op.plus (w 2) 56)) 8 (op.plus (w 12) 0)) 10 (op.plus (w 12) 0)

def length (op : Alu) (w : Registers) (len pos k : Nat) :=
  let t := put (put (put w 12 len) 13 pos) 11 k
  put t 12 (op.minus len pos)

def escape (op : Alu) (w : Registers) :=
  let t := put (put (put w 9 (op.plus (w 11) 0)) 18 (op.plus (w 13) 0)) 16 (op.plus (w 16) 2)
  put (put t 11 (op.plus (w 2) 56)) 10 (op.plus (w 12) 0)

def reserved (op : Alu) (k : Nat) := op.addWord (op.xor (op.ltU k 7) 1) 1

def identify (op : Alu) (w : Registers) (k : Nat) :=
  let t := put (put w 12 k) 10 (op.ltU k 7)
  put (put t 10 (op.xor (op.ltU k 7) 1)) 10 (reserved op k)

structure Code (code : List Insn) (start compact : Nat) : Prop where
  empty : ∀ w, runSegment code rv 1 (start+80) w =
    if w 6 ≠ w 17 then .tail (address (start+249)) w else .tail (address (start+81)) w
  truncated : ∀ op w, runSegment code op 2 (start+81) w =
    .tail (address (start+440)) (put w 10 (op.plus 0 0))
  peek : ∀ op w, runSegment code op 4 (start+249) w =
    .read 1 (op.plus (op.plus (w 5) (w 6)) 0) fun b =>
      let t := Constant.peek op w b
      if b = op.plus 0 255 then .tail (address (start+316)) t else .tail (address (start+253)) t
  mode : ∀ w, runSegment code rv 1 (start+253) w =
    if w 11 = 0 then .tail (address (start+351)) w else .tail (address (start+254)) w
  literal : ∀ op w, runSegment code op 5 (start+254) w =
    runSegment code op 2 (start+257) (Constant.literal op w)
  count : Replay.callTarget code (start+257) = some (address compact)
  test : ∀ w, runSegment code rv 1 (start+259) w =
    if w 10 = 0 then .tail (address (start+437)) w else .tail (address (start+260)) w
  size : ∀ op w, runSegment code op 5 (start+260) w =
    .read 8 (op.plus (w 8) 8) fun len =>
    .read 8 (op.plus (w 8) 16) fun pos =>
    .read 8 (op.plus (w 2) 56) fun k =>
      let t := length op w len pos k
      if t 12 < k then .tail (address (start+63)) t else .tail (address (start+265)) t
  tail : ∀ op w, runSegment code op 2 (start+265) w =
    .tail (address (start+434)) (put w 10 (op.plus (w 8) 0))
  escape : ∀ op w, runSegment code op 8 (start+316) w =
    .write 8 (op.plus (w 12) 16) (op.plus (w 16) 2)
      (runSegment code op 2 (start+322) (Constant.escape op w))
  id : Replay.callTarget code (start+322) = some (address compact)
  valid : ∀ w, runSegment code rv 1 (start+324) w =
    if w 10 = 0 then .tail (address (start+437)) w else .tail (address (start+325)) w
  classify : ∀ op w, runSegment code op 5 (start+325) w =
    .read 8 (op.plus (w 2) 56) fun k =>
      let t := identify op w k
      if w 9 ≠ 0 then .tail (address (start+437)) t else .tail (address (start+330)) t
  fail : ∀ op w, runSegment code op 2 (start+63) w =
    .tail (address (start+437)) (put w 10 (op.plus 0 0))

structure Reader (text : List Nat) (start compact take : Nat) : Prop where
  code : Code (loadLinked text 0) start compact
  leaf : Link.Leaf text compact rsCompactBytes
  tail : TailTake text start take

variable {domain : Nat → Prop} {v w : Registers} {pc p len start compact take fuel k : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs rest : List UInt8}

theorem Reader.reject (r : Reader text start compact take)
    (hit : Link.AtPC text domain s fuel (start+437) w a)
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
