import ExecHashChainDispatch

/-! Establish the exact arguments on both nonempty CHAIN paths and
  transport the caller frame across the external ABI stack store. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers} {s : Cpu} {m a : RAM}
  {pc start fuel table user ptr n first stop width size total helper target : Nat}

private theorem ChainArgs.addr {i : Nat}
    (args : ChainArgs domain v w pc m n first stop width size total) (small : i ≤ 184) :
    rv.plus (w 2) i = base v + i := by
  rw [args.sp]
  have := args.stack.top
  have := args.stack.fits 2
  exact Nat.mod_eq_of_lt (by omega)

theorem ChainDispatch.accelerated (code : ChainDispatch (loadLinked text 0) start helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+306) w m)
    (args : ChainArgs domain v w pc m n first stop width size total)
    (active : first < stop) (endBound : stop ≤ 255) (sizeBound : size ≤ 32)
    (source : readLE m 8 (base v+48) = ptr)
    (context : readLE m 8 table = user) (slot : readLE m 8 (table+48) = address target)
    (mapped : Mapped domain 72 table) (room : table+72 ≤ 2^64)
    (field : w 10 = table) (entry : w 6 = address target) :
    let a := storeLE m 8 (base v) (base v+152)
    ∃ t, ChainRequest domain v t pc a (start+314) ptr n first stop width size total ∧
      t 10 = user ∧ readLE a 8 (t 2) = base v+152 ∧
      Link.AtPC text domain s (fuel+8) target t a := by
  let t := chainExternal rv w user ptr start
  have := args.stack.top
  have := args.stack.fits 2
  have len : rv.plus (w 18) 0 = size := by rw [args.size]; exact Nat.mod_eq_of_lt (by omega)
  have index : rv.plus (w 19) 0 = first := by rw [args.first]; exact Nat.mod_eq_of_lt (by omega)
  have frame : Frame domain v t pc m := by
    unfold t chainExternal
    iterate 7 refine Frame.put ?_ _ _ (by decide)
    exact args.toFrame
  have saved := frame.keep (.refl _) (a := storeLE m 8 (base v) (base v+152))
    (fun i lo hi => store_outside _ _ _ _ _ (by omega))
  refine ⟨t, ⟨saved, rfl, args.machine, args.dst, args.size, args.rounds, args.blocks,
    args.addr (i := 184) (by decide), args.count (Nat.ne_of_lt active), rfl, len, index,
    args.stop, args.width⟩, rfl, ?_, ?_⟩
  · rw [frame.sp]
    exact read_store _ _ _ _ (by omega)
  have fits : address target < 2^64 := by rw [← slot]; exact read_fits _ _ _
  have align : address target % 4 = 0 := by unfold address origin; omega
  apply hit.then_segment image (by decide)
  rw [code.external, field, show rv.plus table 0 = table from Nat.mod_eq_of_lt (by omega),
    args.addr (i := 48) (by decide), args.addr (i := 0) (by decide), Nat.add_zero,
    entry, target_aligned fits align]
  refine Link.Reaches.load (fun i lo hi => mapped i lo (by omega)) context ?_
  refine Link.Reaches.load (fun i lo hi => args.stack.mapped i (by omega) (by omega)) source ?_
  rw [dispatch_zero]
  exact Link.Reaches.store (args.addr (i := 152) (by decide)) (.tail _ _ _ _)

theorem ChainDispatch.fallback (code : ChainDispatch (loadLinked text 0) start helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+316) w m)
    (args : ChainArgs domain v w pc m n first stop width size total)
    (active : first < stop) (endBound : stop ≤ 255) (sizeBound : size ≤ 32)
    (source : readLE m 8 (base v+48) = ptr) :
    ∃ t, ChainRequest domain v t pc m (start+324) ptr n first stop width size total ∧
      t 10 = v 10 ∧ t 28 = base v+152 ∧ Link.AtPC text domain s (fuel+6+2) helper t m := by
  let u := chainInternal rv w ptr
  have step : Link.AtPC text domain s (fuel+6) (start+322) u m := by
    apply hit.then_segment image (by decide)
    rw [code.internal, args.addr (i := 48) (by decide)]
    exact Link.Reaches.load (fun i lo hi => args.stack.mapped i (by omega) (by omega))
      source (.tail _ _ _ _)
  have call := step.then_tail image (by decide) (Replay.direct_call code.call _)
  have len : rv.plus (w 18) 0 = size := by rw [args.size]; exact Nat.mod_eq_of_lt (by omega)
  have index : rv.plus (w 19) 0 = first := by rw [args.first]; exact Nat.mod_eq_of_lt (by omega)
  have machine : rv.plus (w 9) 0 = v 10 := by
    rw [args.machine]
    exact Nat.mod_eq_of_lt (args.stack.fits 10)
  refine ⟨put u 1 (address (start+324)), ⟨?_, rfl, args.machine, args.dst, args.size, args.rounds,
    args.blocks,
    args.addr (i := 184) (by decide), args.count (Nat.ne_of_lt active), rfl, len, index,
    args.stop, args.width⟩, machine, args.addr (i := 152) (by decide), call⟩
  unfold u chainInternal
  iterate 7 refine Frame.put ?_ _ _ (by decide)
  exact args.toFrame

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
