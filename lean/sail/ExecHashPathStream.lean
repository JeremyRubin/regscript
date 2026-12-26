import ExecHashPathNode

/-! The node and sibling reads finish before the charge. Both node
  sources write their descriptor at +104, leaving +88 for siblings. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {text : List Nat} {v w : Registers} {m : RAM} {s : Cpu}
  {pc start site fuel source take index width size len : Nat} {mode sel : UInt8}

private theorem PathArgs.addr {offset : Nat} (args : PathArgs domain v w pc m index width size mode)
    (inside : offset < 1224) : rv.plus (w 2) offset = base v+offset := by
  rw [args.sp]
  have := args.stack.top
  have := args.stack.fits 2
  exact Nat.mod_eq_of_lt (by omega)

theorem PathNodeCode.readSource (code : PathNodeCode (loadLinked text 0) start source take)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+104) w m)
    (args : PathArgs domain v w pc m index width size mode) (selector : w 11 = sel.toNat) :
    ∃ t, PathArgs domain v t pc m index width size mode ∧ t 1 = address (start+108) ∧
      t 10 = v 10 ∧ t 11 = sel.toNat ∧ t 12 = base v+120 ∧
      Link.AtPC text domain s (fuel+2+2) source t m := by
  have setup := hit.then_tail image (by decide) (code.sourceSetup rv w)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.sourceCall _)
  have machine : rv.plus (w 9) 0 = v 10 := by
    rw [args.machine]
    exact Nat.mod_eq_of_lt (args.stack.fits 10)
  let t := put (put (put w 12 (rv.plus (w 2) 120)) 10 (rv.plus (w 9) 0)) 1 (address (start+108))
  refine ⟨t, ?_, rfl, machine, selector, args.addr (offset := 120) (by decide), call⟩
  unfold t
  iterate 3 refine PathArgs.put ?_ _ _ (by decide)
  exact args

theorem PathNodeCode.stream (code : PathNodeCode (loadLinked text 0) start source take)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+253) w m)
    (args : PathArgs domain v w pc m index width size mode) (room : v 10+40 < 2^64) :
    ∃ t, PathArgs domain v t pc m index width size mode ∧ t 1 = address (start+258) ∧
      t 10 = v 10+40 ∧ t 11 = size ∧ t 12 = base v+120 ∧
      Link.AtPC text domain s (fuel+3+2) take t m := by
  have setup := hit.then_tail image (by decide) (code.streamSetup rv w)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.streamCall _)
  have cursor : rv.plus (w 9) 40 = v 10+40 := by
    rw [args.machine]
    exact Nat.mod_eq_of_lt room
  have small : w 18 < 2^64 := by
    obtain ⟨_, _, ready, _⟩ := hit
    obtain ⟨x, value, _⟩ := ready.gprs 17
    change x.toNat = w 18 at value
    rw [← value]
    exact x.isLt
  have amount : rv.plus (w 18) 0 = size := (Nat.mod_eq_of_lt small).trans args.len
  refine ⟨_, ?_, rfl, cursor, amount, args.addr (offset := 120) (by decide), call⟩
  unfold pathTake
  iterate 4 refine PathArgs.put ?_ _ _ (by decide)
  exact args

theorem PathNodeCode.fromSource (code : PathNodeCode (loadLinked text 0) start source take)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+108) w m)
    (ok : w 10 = 1) : Link.AtPC text domain s (fuel+1+1) (start+259) w m :=
  (code.sourceCheck.pass image hit ok).then_tail image (by decide) (code.jump w)

theorem ReadCheck.rejectPath (code : ReadCheck (loadLinked text 0) site (start+288))
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel site w m) (args : PathArgs domain v w pc m index width size mode)
    (failed : w 10 = 0) : PolicyOp.Answer text domain s v pc m false := by
  have check := code.test w
  rw [if_pos failed] at check
  exact args.toFrame.answer layout image (hit.then_tail image (by decide) check) failed

theorem PathNodeCode.siblings (code : PathNodeCode (loadLinked text 0) start source take)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+259) w m)
    (args : PathArgs domain v w pc m index width size mode)
    (node : readLE m 8 (base v+128) = len) (room : v 10+40 < 2^64) (bound : size ≤ 32) :
    if len = size then
      ∃ t, PathArgs domain v t pc m index width size mode ∧ t 1 = address (start+267) ∧
        t 10 = v 10+40 ∧ t 11 = mode.toNat%128 * size ∧ t 12 = base v+104 ∧
        t 20 = mode.toNat%128 ∧ Link.AtPC text domain s (fuel+2+4+2) take t m
    else PolicyOp.Answer text domain s v pc m false := by
  let r := put w 10 len
  have frame : PathArgs domain v r pc m index width size mode := args.put 10 len (by decide)
  have check : Link.AtPC text domain s (fuel+2)
      (if len ≠ size then start+287 else start+261) r m := by
    apply hit.then_segment image (by decide)
    rw [code.size, args.addr (offset := 128) (by decide), args.len]
    refine Link.Reaches.load (fun i lo hi => args.stack.mapped i (by omega) (by omega)) node ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  split <;> rename_i fits
  case isFalse =>
    rw [if_pos fits] at check
    exact frame.toFrame.abort layout image check
  rw [if_neg (fun ne => ne fits)] at check
  have setup := check.then_tail image (by decide) (code.siblingSetup rv r)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.siblingCall _)
  have cursor : rv.plus (r 9) 40 = v 10+40 := by
    rw [frame.machine]
    exact Nat.mod_eq_of_lt room
  have depth : rv.mask (r 22) 127 = mode.toNat%128 := by
    rw [frame.flags]
    exact Nat.and_two_pow_sub_one_eq_mod _ 7
  have amount : rv.mul (rv.mask (r 22) 127) (r 18) = mode.toNat%128 * size := by
    rw [depth,frame.len]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul
      (show mode.toNat%128 ≤ 127 by omega) bound) (by decide))
  refine ⟨_, ?_, rfl, cursor, amount, frame.addr (offset := 104) (by decide), depth, call⟩
  unfold pathSiblings
  iterate 5 refine PathArgs.put ?_ _ _ (by decide)
  exact frame

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
