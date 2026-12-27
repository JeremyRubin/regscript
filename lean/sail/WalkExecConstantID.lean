import WalkExecConstantTag

/-! For an assigned constant, the escape and its one-byte CompactSize ID
  both belong to this frame. Run the linked decoder and the execution
  guard, preserving the destination and the original walk spills. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc p len start policy pos fuel : Nat} {b id : UInt8} {rest : List UInt8}

theorem ConstantCode.escaped (code : ConstantCode text start policy)
    (caller : Caller domain v pc p len) (tag : ConstantTag domain v w pc pos b m)
    (hit : Link.AtPC text domain s fuel (start+316) w m)
    (input : OperandReader (v 12) p len m (255::id::rest))
    (size : len = pos+3+rest.length) (valid : id.toNat ≤ ReleaseConstantFields.lastID) :
    ∃ a, Outside v a m ∧ OperandReader (v 12) p len a rest ∧
      ∃ k t, Frame domain v pc t a ∧ t 8 = lo b ∧ t 18 = v 10 ∧ t 12 = id.toNat ∧
        Link.AtPC text domain s k (start+332) t a := by
  obtain ⟨compact, _, r⟩ := code.read
  let z := OperandReader.advance (v 12) len (255::id::rest) 1 m
  let t := put (Constant.escape rv w) 1 (address (start+324))
  have frame : Frame domain v pc t m := by
    unfold t Constant.escape
    iterate 6 refine Frame.write ?_ _ _ (by decide)
    exact tag.toFrame
  have call : Link.AtPC text domain s (fuel+8) compact t z := by
    have := input.room
    have := input.fits
    have step : rv.plus (w 16) 2 = len-((255 : UInt8)::id::rest).length+1 := by
      rw [tag.header, List.length_cons, List.length_cons]
      change (pos+2) % 2^64 = _
      omega
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.code.escape, Replay.direct_call r.code.id, tag.reader, step,
      show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have arg : t 10 = v 12 := by
    change rv.plus (w 12) 0 = v 12
    rw [tag.reader]; exact Nat.mod_eq_of_lt (caller.fits 12)
  have slot : t 11 = base v+56 := by
    change rv.plus (w 2) 56 = base v+56
    rw [tag.sp]; exact Nat.mod_eq_of_lt (by have := caller.top; have := caller.fits 2; omega)
  have mode : t 9 = 0 := by
    change rv.plus (w 11) 0 = 0
    rw [tag.mode]; rfl
  have machine : t 18 = v 10 := by
    change rv.plus (w 13) 0 = v 10
    rw [tag.machine]; exact Nat.mod_eq_of_lt (caller.fits 10)
  have live : Frame domain v pc t z := frame.advance caller (fun _ _ => rfl)
  have data : OperandReader (v 12) p len z (id::rest) := input.skip (k := 1) (by simp)
  have same : Outside v m m := fun _ _ _ => rfl
  obtain ⟨u, abi, active, away, status, back, out⟩ := live.compact r.leaf call
    (next := start+324) rfl arg slot (by decide) caller data same.advance
  have read : VM.readCompact (id::rest) = some (id.toNat,rest) := by
    have small : id < 253 := Nat.lt_of_le_of_lt valid ReleaseConstantFields.lastID_small
    simp [VM.readCompact, small]
  rw [read] at status
  have one : u 10 = 1 := status
  have test := r.code.valid u
  rw [if_neg (by omega)] at test
  have loaded := back.then_tail r.leaf.toImage (by decide) test
  obtain ⟨fields, value⟩ := out _ _ read
  let next := Constant.identify rv u id.toNat
  have guard : Link.AtPC text domain s (fuel+8+80+1+5) (start+330) next
      (Compact.after (v 12) (base v+56) p len (id::rest) z) := by
    have := caller.top
    have := caller.room
    have := caller.fits 2
    apply loaded.then_segment r.leaf.toImage (by decide)
    rw [r.code.classify, active.sp,
      show rv.plus (base v) 56 = base v+56 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => caller.stack i (by omega) (by omega)) value ?_
    dsimp only
    rw [abi 9 rfl, mode, if_neg (by simp)]
    exact Link.Reaches.tail _ _ _ _
  have limit := code.bound rv next
  dsimp only at limit
  rw [if_neg (show ¬rv.plus 0 6 < next 12 from Nat.not_lt_of_ge valid)] at limit
  refine ⟨_, away, fields, _, put next 13 (rv.plus 0 6), ?_, (abi 8 rfl).trans tag.dst,
    (abi 18 rfl).trans machine, rfl,
    guard.then_tail r.leaf.toImage (by decide) limit⟩
  unfold next Constant.identify
  iterate 5 refine Frame.write ?_ _ _ (by decide)
  exact active

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
