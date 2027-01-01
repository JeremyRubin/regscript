import ExecPolicyByteUnaryCursor
import ExecPolicyBytePrefix

/-! One induction covers both byte traversals. The preserved
  original operand supplies each load, while the output prefix
  tracks exactly the stores already executed. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

variable {domain : Nat → Prop} {v w : Registers} {m a : RAM} {s : Cpu} {text : List Nat}
  {pc policy first loop exit fuel i j n : Nat} {rev : Bool} {xs : Bytes}

namespace UnaryPath

private theorem scan {w : Registers} {a : RAM} {fuel n : Nat}
    (path : UnaryPath (loadLinked text 0) policy rev first loop exit)
    (image : Link.Image text) (input : SourceOp.Borrow domain m i xs)
    (safe : Safe v i xs) (bound : xs.length ≤ 520)
    (hit : Link.AtPC text domain s fuel loop w a)
    (cur : Cursor domain v w pc m rev i xs.length n)
    (pre : Prefix v m a ((kind rev).output xs []) n) (valid : n < xs.length) :
    Done text domain s v pc policy m ((kind rev).output xs []) := by
  obtain ⟨x, y, rx, wy, byte⟩ := expected rev valid
  have next := cur.advance valid bound input.room x.toNat
  have wrote := pre.step (by omega) wy
  have pos := (List.getElem?_eq_some_iff.mp rx).choose
  have value := pre.keep input safe
  have step : Link.AtPC text domain s (fuel+count rev) (if n+1 ≠ xs.length then loop else exit)
      (advance rev rv w x.toNat) (storeLE a 1 (base v+16+n) y.toNat) := by
    have := input.room
    have := cur.live.stack.top
    have := cur.live.stack.fits 2
    apply hit.then_segment image (by cases rev <;> decide)
    rw [path.byte, cur.srcPtr valid, cur.dstPtr,
      show rv.plus (i + index rev xs.length n) 0 = i + index rev xs.length n from
        Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v+16+n) 0 = base v+16+n from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => value.mapped k (by omega) (by omega))
      (value.bytes _ _ rx) ?_
    refine Link.Reaches.store byte ?_
    dsimp only
    rw [next.dstPtr, cur.limit]
    simp only [ne_eq, Nat.add_left_cancel_iff]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases more : n+1 < xs.length
  · rw [if_pos (by omega)] at step
    exact path.scan image input safe bound step next wrote more
  rw [if_neg (by omega)] at step
  have endPtr := step.then_tail image (by decide) (path.finish _)
  rw [show n+1 = ((kind rev).output xs []).length by rw [length]; omega] at wrote
  exact wrote.done (wrote.active next.live).toFrame next.live.machine next.live.dest
    (next.size.trans (length rev xs).symm) endPtr
termination_by xs.length - n
decreasing_by omega

private theorem run (path : UnaryPath (loadLinked text 0) policy rev first loop exit)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel first w m)
    (ready : Ready domain v w pc m i j xs []) :
    Done text domain s v pc policy m ((kind rev).output xs []) := by
  have size := ready.size
  have bound := ready.bound
  simp only [List.length_nil, Nat.max_zero] at size bound
  have pre := Prefix.start v m ((kind rev).output xs [])
  have edge := path.empty w
  by_cases empty : xs.length = 0
  · rw [if_pos (size.trans empty)] at edge
    have full := (length rev xs).trans empty
    exact (show Prefix v m m ((kind rev).output xs []) ((kind rev).output xs []).length by
      rw [full]; exact pre).done ready.toFrame ready.machine ready.dest (size.trans (length rev xs).symm)
        (hit.then_tail image (by decide) edge)
  rw [if_neg (by omega)] at edge
  have next := hit.then_tail image (by decide) edge
  have init : Link.AtPC text domain s (fuel+1+setup rev) loop (start rev rv w i) m := by
    have := ready.stack.top
    have := ready.stack.fits 2
    apply next.then_segment image (by cases rev <;> decide)
    rw [path.init, ready.sp,
      show rv.plus (base v) 576 = base v+576 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => ready.stack.mapped k (by omega) (by omega))
      ready.first.pointer (Link.Reaches.tail _ _ _ _)
  exact path.scan image ready.first.value ready.leftSafe bound init
    (Cursor.start rev ready.toActive size bound ready.first.value.room (by omega)) pre (by omega)

end UnaryPath

theorem UnaryCode.run {kind : Kind} (code : UnaryCode (loadLinked text 0) policy)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if v 12 = 41 then policy+464 else policy+267) w m)
    (ready : Ready domain v w pc m i j xs []) (op : v 12 = kind.code.toNat)
    (unary : kind.binary = false) : Done text domain s v pc policy m (kind.output xs []) := by
  rw [op] at hit
  cases kind with
  | invert => exact code.invert.run image hit ready
  | reverse => exact code.reverse.run image hit ready
  | _ => contradiction

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
