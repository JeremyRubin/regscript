import WalkConstant

/-! The escape byte is consumed before reading the ID. Only a
  canonical CompactSize value above the last assigned ID is a marker. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Constant

variable {domain : Nat → Prop} {v w : Registers} {pc p len start compact take fuel k : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs rest : List UInt8} {b tag : UInt8}

private theorem Reader.identify (r : Reader text start compact take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+325) w a)
    (frame : Frame domain v pc w a) (same : Outside v a m) (scan : w 9 ≠ 0)
    (input : OperandReader (v 12) p len a rest) (out : readLE a 8 (base v+56) = k) :
    OperandStep text domain s v pc p len m
      (if k > 6 then some .success else some (.op [255,k.toUInt8] rest)) := by
  have live (op : Alu) : Frame domain v pc (Constant.identify op w k) a := by
    unfold Constant.identify
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have next : Link.AtPC text domain s (fuel+5) (start+437) (Constant.identify rv w k) a := by
    have := h.top
    have := h.room
    have := h.fits 2
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.code.classify, frame.sp,
      show rv.plus (base v) 56 = base v+56 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) out ?_
    dsimp only
    rw [if_pos scan]
    exact Link.Reaches.tail _ _ _ _
  have status := r.tail.exit_.packed next (live rv)
  have value (op : Alu) : Constant.identify op w k 10 = reserved op k := rfl
  rw [value, reserved_id] at status
  by_cases marker : k > 6
  · rw [if_pos marker] at status ⊢
    exact ⟨_, same, status⟩
  rw [if_neg marker] at status ⊢
  exact ⟨_, same, status, input⟩

theorem Reader.escaped (r : Reader text start compact take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+316) w a)
    (frame : Frame domain v pc w a) (same : Outside v a m)
    (input : OperandReader (v 12) p len a (255::bs))
    (rd : w 12 = v 12) (mode : w 11 = v 11) (scan : v 11 ≠ 0)
    (pos : w 16 + 1 = len-((255 : UInt8)::bs).length) :
    OperandStep text domain s v pc p len m (ReleaseConstantFields.frame (255::bs)) := by
  let z := OperandReader.advance (v 12) len (255::bs) 1 a
  let t := put (escape rv w) 1 (address (start+324))
  have args : Frame domain v pc t a := by
    unfold t escape
    iterate 6 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have call : Link.AtPC text domain s (fuel+8) compact t z := by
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
  have slot : t 11 = base v+56 := by
    change rv.plus (w 2) 56 = base v+56
    rw [frame.sp]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  have saved : t 9 = v 11 := by
    change rv.plus (w 11) 0 = v 11
    rw [mode]; exact Nat.mod_eq_of_lt (h.fits 11)
  have live : Frame domain v pc t z := args.advance h (fun _ _ => rfl)
  have data : OperandReader (v 12) p len z bs := input.skip (k := 1) (by simp)
  obtain ⟨u, abi, active, away, status, back, out⟩ := live.compact r.leaf call
    (next := start+324) rfl arg slot (by decide) h data same.advance
  have test := r.code.valid u
  rw [ReleaseConstantFields.frame, if_pos rfl]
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
    have scanning : u 9 ≠ 0 := by rw [abi 9 rfl, saved]; exact scan
    exact r.identify h (back.then_tail r.leaf.toImage (by decide) test) active away
      scanning fields value

end Constant

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
