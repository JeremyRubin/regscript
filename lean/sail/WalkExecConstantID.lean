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

theorem ConstantCode.readID (code : ConstantCode text start policy)
    (caller : Caller domain v pc p len) (tag : ConstantTag domain v w pc pos b m)
    (hit : Link.AtPC text domain s fuel (start+348) w m)
    (input : OperandReader (v 12) p len m (255::id::rest))
    (size : len = pos+3+rest.length) (small : id < 253) :
    ∃ a, Outside v a m ∧ OperandReader (v 12) p len a rest ∧
      ∃ k t, Frame domain v pc t a ∧ t 9 = lo b ∧ t 19 = v 10 ∧ t 12 = id.toNat ∧ t 8 = 0 ∧
        Link.AtPC text domain s k (if 16 ≤ id.toNat ∧ id.toNat ≤ 22 then start+360 else start+427) t a := by
  obtain ⟨compact, _, r⟩ := code.read
  let z := OperandReader.advance (v 12) len (255::id::rest) 1 m
  let t := put (Constant.escape rv w) 1 (address (start+355))
  have frame : Frame domain v pc t m := by
    unfold t Constant.escape
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact tag.toFrame
  have call : Link.AtPC text domain s (fuel+7) compact t z := by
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
  have slot : t 11 = base v+40 := by
    change rv.plus (w 2) 40 = base v+40
    rw [tag.sp]; exact Nat.mod_eq_of_lt (by have := caller.top; have := caller.fits 2; omega)
  have dst : t 9 = lo b := by
    change rv.plus (w 13) 0 = _
    rw [tag.dst, show lo b = b.toNat % 16 from Nat.and_two_pow_sub_one_eq_mod _ 4]
    exact Nat.mod_eq_of_lt (by omega)
  have live : Frame domain v pc t z := frame.advance caller (fun _ _ => rfl)
  have data : OperandReader (v 12) p len z (id::rest) := input.skip (k := 1) (by simp)
  have same : Outside v m m := fun _ _ _ => rfl
  obtain ⟨u, abi, active, away, status, back, out⟩ := live.compact r.leaf call
    (next := start+355) rfl arg slot (by decide) caller data same.advance
  have read : VM.readCompact (id::rest) = some (id.toNat,rest) := by
    simp [VM.readCompact, small]
  rw [read] at status
  have one : u 10 = 1 := status
  have test := r.code.valid u
  rw [if_neg (by omega)] at test
  have loaded := back.then_tail r.leaf.toImage (by decide) test
  obtain ⟨fields, value⟩ := out _ _ read
  let next := Constant.selector rv u id.toNat
  have guard : Link.AtPC text domain s (fuel+7+80+1+4)
      (if 16 ≤ id.toNat ∧ id.toNat ≤ 22 then start+360 else start+427) next
      (Compact.after (v 12) (base v+40) p len (id::rest) z) := by
    have := caller.top
    have := caller.room
    have := caller.fits 2
    apply loaded.then_segment r.leaf.toImage (by decide)
    rw [r.code.classify, active.sp,
      show rv.plus (base v) 40 = base v+40 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => caller.stack i (by omega) (by omega)) value ?_
    dsimp only
    have bound : rv.plus 0 6 < rv.plus id.toNat (2^64-16) ↔ ¬ (16 ≤ id.toNat ∧ id.toNat ≤ 22) :=
      (show ∀ i : Fin 256, rv.plus 0 6 < rv.plus i.val (2^64-16) ↔
        ¬ (16 ≤ i.val ∧ i.val ≤ 22) by decide +kernel) id.toFin
    by_cases sel : 16 ≤ id.toNat ∧ id.toNat ≤ 22
    · rw [if_pos sel, if_neg (mt bound.mp (fun ne => ne sel))]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg sel, if_pos (bound.mpr sel)]
    exact Link.Reaches.tail _ _ _ _
  refine ⟨_, away, fields, _, next, ?_, (abi 9 rfl).trans dst,
    (abi 19 rfl).trans tag.machine, rfl, (abi 8 rfl).trans tag.mode, guard⟩
  unfold next Constant.selector
  iterate 3 refine Frame.write ?_ _ _ (by decide)
  exact active

theorem ConstantCode.escaped (code : ConstantCode text start policy)
    (caller : Caller domain v pc p len) (tag : ConstantTag domain v w pc pos b m)
    (hit : Link.AtPC text domain s fuel (start+348) w m)
    (input : OperandReader (v 12) p len m (255::id::rest))
    (size : len = pos+3+rest.length) (valid : id.toNat ≤ ReleaseConstantFields.lastID) :
    ∃ a, Outside v a m ∧ OperandReader (v 12) p len a rest ∧
      ∃ k t, Frame domain v pc t a ∧ t 9 = lo b ∧ t 19 = v 10 ∧ t 12 = id.toNat ∧
        Link.AtPC text domain s k (start+433) t a := by
  obtain ⟨_, same, data, _, t, live, dst, machine, index, mode, selected⟩ :=
    code.readID caller tag hit input size (Nat.lt_of_le_of_lt valid ReleaseConstantFields.lastID_small)
  change id.toNat ≤ 6 at valid
  rw [if_neg (by omega)] at selected
  obtain ⟨_, _, r⟩ := code.read
  have test := r.code.standard rv t
  rw [if_neg (by rw [mode]; simp)] at test
  have picked := selected.then_tail r.leaf.toImage (by decide) test
  let u := Constant.identify rv t (t 12)
  have limit := code.bound rv u
  dsimp only at limit
  have below : u 12 ≤ rv.plus 0 6 := by
    change t 12 ≤ 6
    rw [index]; exact valid
  rw [if_neg (Nat.not_lt_of_ge below)] at limit
  refine ⟨_, same, data, _, put u 11 (rv.plus 0 6), ?_, dst, machine, index,
    picked.then_tail r.leaf.toImage (by decide) limit⟩
  unfold u Constant.identify
  iterate 4 refine Frame.write ?_ _ _ (by decide)
  exact live

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
