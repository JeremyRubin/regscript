import WalkConstant

/-! After the escape, canonical IDs 16 through 22 go to rs_initial_state.
  Its scan entry returns COMPLETE before allocating a frame. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Constant

variable {domain : Nat → Prop} {v w : Registers} {pc p len start compact take fuel k : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs rest : List UInt8} {b tag : UInt8}

private theorem Reader.initial (r : Reader text start compact take)
    (hit : Link.AtPC text domain s fuel (start+360) w a)
    (frame : Frame domain v pc w a) (same : Outside v a m)
    (scan : rv.plus (w 8) 0 ≠ 0) (input : OperandReader (v 12) p len a rest) :
    OperandStep text domain s v pc p len m (some (.op [255,k.toUInt8] rest)) := by
  let u := put (initialArgs rv w) 1 (address (start+365))
  have args : Frame domain v pc u a := by
    unfold u initialArgs
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have setup := r.code.initial rv w
  rw [Replay.direct_call r.code.call] at setup
  have call := hit.then_tail r.leaf.toImage (by decide) setup
  have guard := r.code.modeTest u
  rw [if_neg (show u 13 ≠ 0 from scan)] at guard
  have short := call.then_tail r.leaf.toImage (by decide) guard
  have ret := r.code.scanned rv u
  rw [show u 1 = address (start+365) from rfl,
    target_aligned r.code.aligned (by unfold address origin; omega), dispatch_zero] at ret
  have next := short.then_tail r.leaf.toImage (by decide) ret
  have done := next.then_tail r.leaf.toImage (by decide) (r.code.back _)
  exact ⟨_, same, r.tail.exit_.packed done (args.write 10 _ (by decide)), input⟩

private theorem above (k : Nat) (bound : k < 2^64) :
    6 < (k + (2^64 - 16)) % 2^64 ↔ ¬ (16 ≤ k ∧ k ≤ 22) := by
  by_cases small : k < 16
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [show k + (2^64 - 16) = k - 16 + 2^64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem selectDestination (w : Registers) (start k : Nat) (bound : k < 2^64) :
    (if rv.plus 0 6 < rv.plus k (2^64-16) then Trace.tail (address (start+427)) w
      else Trace.tail (address (start+360)) w) =
      Trace.tail (address (if 16 ≤ k ∧ k ≤ 22 then start+360 else start+427)) w := by
  have outside : rv.plus 0 6 < rv.plus k (2^64-16) ↔ ¬(16 ≤ k ∧ k ≤ 22) := above k bound
  by_cases selected : 16 ≤ k ∧ k ≤ 22
  · rw [if_neg (fun e => outside.mp e selected), if_pos selected]
  rw [if_pos (outside.mpr selected), if_neg selected]

private theorem Reader.identify (r : Reader text start compact take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+356) w a)
    (frame : Frame domain v pc w a) (same : Outside v a m) (mode : w 8 = v 11)
    (scan : v 11 ≠ 0) (input : OperandReader (v 12) p len a rest)
    (out : readLE a 8 (base v+40) = k) :
    OperandStep text domain s v pc p len m (some (idFrame k rest)) := by
  let t := selector rv w k
  have live : Frame domain v pc t a := by
    unfold t selector
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have next : Link.AtPC text domain s (fuel+4)
      (if 16 ≤ k ∧ k ≤ 22 then start+360 else start+427) t a := by
    have := h.top
    have := h.room
    have := h.fits 2
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.code.classify, frame.sp,
      show rv.plus (base v) 40 = base v+40 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) out ?_
    dsimp only
    have bound : k < 2^64 := by rw [← out]; exact read_fits a 8 (base v+40)
    rw [selectDestination _ _ _ bound]
    exact Link.Reaches.tail _ _ _ _
  unfold idFrame
  by_cases selected : 16 ≤ k ∧ k ≤ 22
  · rw [if_pos selected] at next ⊢
    have active : rv.plus (t 8) 0 ≠ 0 := by
      rw [show t 8 = v 11 from mode, show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (h.fits 11)]
      exact scan
    exact r.initial (k := k) next live same active input
  rw [if_neg selected] at next ⊢
  have classify := r.code.standard rv t
  dsimp only at classify
  rw [if_pos (show t 8 ≠ 0 by rw [show t 8 = v 11 from mode]; exact scan)] at classify
  have kept : Frame domain v pc (Constant.identify rv t (t 12)) a := by
    unfold Constant.identify
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact live
  have status := r.tail.exit_.packed (next.then_tail r.leaf.toImage (by decide) classify) kept
  have value (op : Alu) : Constant.identify op t (t 12) 10 = reserved op k := rfl
  rw [value, reserved_id] at status
  by_cases marker : k > 6
  · rw [if_pos marker] at status ⊢
    exact ⟨_, same, status⟩
  rw [if_neg marker] at status ⊢
  exact ⟨_, same, status, input⟩

theorem Reader.escaped (r : Reader text start compact take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+348) w a)
    (frame : Frame domain v pc w a) (same : Outside v a m)
    (input : OperandReader (v 12) p len a (255::bs))
    (rd : w 12 = v 12) (mode : w 8 = v 11) (scan : v 11 ≠ 0)
    (pos : w 16 + 1 = len-((255 : UInt8)::bs).length) :
    OperandStep text domain s v pc p len m (activeFrame (255::bs)) := by
  let z := OperandReader.advance (v 12) len (255::bs) 1 a
  let t := put (escape rv w) 1 (address (start+355))
  have args : Frame domain v pc t a := by
    unfold t escape
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have call : Link.AtPC text domain s (fuel+7) compact t z := by
    have := input.room
    have := input.fits
    have limit := input.remaining
    rw [List.length_cons] at limit pos
    have step : rv.plus (w 16) 2 = len-((255 : UInt8)::bs).length+1 := by
      change (w 16 + 2) % 2^64 = _
      rw [List.length_cons]; omega
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.code.escape, Replay.direct_call r.code.id, rd, step,
      show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have arg : t 10 = v 12 := by
    change rv.plus (w 12) 0 = v 12
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have slot : t 11 = base v+40 := by
    change rv.plus (w 2) 40 = base v+40
    rw [frame.sp]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  have saved : t 8 = v 11 := mode
  have live : Frame domain v pc t z := args.advance h (fun _ _ => rfl)
  have data : OperandReader (v 12) p len z bs := input.skip (k := 1) (by simp)
  obtain ⟨u, abi, active, away, status, back, out⟩ := live.compact r.leaf call
    (next := start+355) rfl arg slot (by decide) h data same.advance
  have test := r.code.valid u
  rw [activeFrame]
  cases read : VM.readCompact bs with
  | none =>
    rw [read] at status
    have zero : u 10 = 0 := status
    rw [if_pos zero] at test
    exact r.reject (back.then_tail r.leaf.toImage (by decide) test) active away zero
  | some pair =>
    obtain ⟨k, rest⟩ := pair
    rw [read] at status
    have one : u 10 = 1 := status
    rw [if_neg (by omega)] at test
    obtain ⟨fields, value⟩ := out _ _ read
    have scanning : u 8 = v 11 := (abi 8 rfl).trans saved
    exact r.identify h (back.then_tail r.leaf.toImage (by decide) test) active away
      scanning scan fields value

end Constant

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
