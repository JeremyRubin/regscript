import WalkConstant

/-! The literal path rechecks the decoded length against the active
  suffix before calling the shared NULL-output span reader. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Constant

variable {domain : Nat → Prop} {v w : Registers} {pc p len start compact take fuel k : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs rest : List UInt8} {b tag : UInt8}

private theorem Reader.finish (r : Reader text start compact take)
    (h : Caller domain v pc p len)
    (step : Link.AtPC text domain s fuel
      (if rest.length < k then start+63 else start+265) w a)
    (live : Frame domain v pc w a) (same : Outside v a m) (rd : w 8 = v 12)
    (input : OperandReader (v 12) p len a rest) (count : w 11 = k) :
    OperandStep text domain s v pc p len m (Wire.fixed k rest) := by
  by_cases short : rest.length < k
  · rw [if_pos short] at step
    rw [fixed_span, if_neg (by omega)]
    exact r.reject (step.then_tail r.leaf.toImage (by decide) (r.code.fail rv w))
      (live.write 10 _ (by decide)) same rfl
  rw [if_neg short] at step
  have tail := step.then_tail r.leaf.toImage (by decide) (r.code.tail rv w)
  have ptr : rv.plus (w 8) 0 = v 12 := by
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  exact r.tail.run tail (live.write 10 _ (by decide)) h input same ptr count

private theorem Reader.size (r : Reader text start compact take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+260) w a)
    (frame : Frame domain v pc w a) (rd : w 8 = v 12)
    (input : OperandReader (v 12) p len a rest) (out : readLE a 8 (base v+56) = k) :
    Link.AtPC text domain s (fuel+5) (if rest.length < k then start+63 else start+265)
      (length rv w len (len-rest.length) k) a := by
  have := h.top
  have := h.room
  have := h.fits 2
  have := input.room
  have := input.remaining
  have := input.fits
  have val (op : Alu) : length op w len (len-rest.length) k 12 =
      op.minus len (len-rest.length) := rfl
  have remaining : rv.minus len (len-rest.length) = rest.length := by
    change (len + 2^64 - (len-rest.length)) % 2^64 = rest.length
    omega
  apply hit.then_segment r.leaf.toImage (k := 5) (by decide)
  rw [r.code.size, rd, frame.sp,
    show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 56 = base v+56 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.header i (by omega) (by omega)) input.size ?_
  refine Link.Reaches.load (fun i lo hi => h.header i (by omega) (by omega)) input.pos ?_
  refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) out ?_
  dsimp only
  rw [val, remaining]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Reader.payload (r : Reader text start compact take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+260) w a)
    (frame : Frame domain v pc w a) (same : Outside v a m) (rd : w 8 = v 12)
    (input : OperandReader (v 12) p len a rest) (out : readLE a 8 (base v+56) = k) :
    OperandStep text domain s v pc p len m (Wire.fixed k rest) := by
  let t := length rv w len (len-rest.length) k
  have live : Frame domain v pc t a := by
    unfold t length
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have step := r.size h hit frame rd input out
  have values (op : Alu) : length op w len (len-rest.length) k 8 = w 8 ∧
      length op w len (len-rest.length) k 11 = k := ⟨rfl, rfl⟩
  exact r.finish h step live same ((values rv).1.trans rd) input (values rv).2

theorem Reader.literal (r : Reader text start compact take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+253) w a)
    (frame : Frame domain v pc w a) (same : Outside v a m)
    (input : OperandReader (v 12) p len a (tag::bs))
    (rd : w 12 = v 12) (scan : w 11 ≠ 0) (plain : tag ≠ 255) :
    OperandStep text domain s v pc p len m (ReleaseConstantFields.frame (tag::bs)) := by
  have mode := r.code.mode w
  rw [if_neg scan] at mode
  have first := hit.then_tail r.leaf.toImage (by decide) mode
  have setup := r.code.literal rv w
  rw [Replay.direct_call r.code.count] at setup
  have call := first.then_tail r.leaf.toImage (by decide) setup
  have args : Frame domain v pc (put (Constant.literal rv w) 1 (address (start+259))) a := by
    unfold Constant.literal
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have ptr : rv.plus (w 12) 0 = v 12 := by rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have slot : rv.plus (w 2) 56 = base v+56 := by
    rw [frame.sp]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  obtain ⟨t, abi, live, away, status, back, out⟩ := args.compact r.leaf call
    (next := start+259) rfl ptr slot (by decide) h input same
  have test := r.code.test t
  rw [ReleaseConstantFields.frame, if_neg plain]
  cases read : VM.readCompact (tag::bs) with
  | none =>
    rw [read] at status
    have zero : t 10 = 0 := status
    rw [if_pos zero] at test
    exact r.reject (back.then_tail r.leaf.toImage (by decide) test) live away zero
  | some pair =>
    obtain ⟨k, rest⟩ := pair
    rw [read] at status
    have one : t 10 = 1 := status
    rw [if_neg (by omega)] at test
    obtain ⟨data, field⟩ := out _ _ read
    exact literal_frame read (r.payload h (back.then_tail r.leaf.toImage (by decide) test)
      live away ((abi 8 rfl).trans ptr) data field)

end Constant

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
