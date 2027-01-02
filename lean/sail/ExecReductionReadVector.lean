import ExecReductionReadBytes
import ExecDigitsChargeCheck

/-! The vector path resolves the second source into the lower descriptor.
  A failed lookup or unequal lengths reject before mode selection. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionRead

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel byte source leftLen rightLen : Nat}
  {src flags : UInt8}

theorem vector (code : ReductionRead (loadLinked text 0) start byte source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+512) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (room : v 10+352 ≤ 2^64) (selector : readLE m 1 (base v+1559) = src.toNat) :
    ∃ u n, ByteCaller domain v u pc m ∧ u 10 = v 10 ∧ u 12 = base v+1560 ∧
      SourceOp.Args u (start+517) src ∧ Link.AtPC text domain s n source u m := by
  let t := put (put (put w 11 src.toNat) 12 (base v+1560)) 10 (v 10)
  have := active.stack.top
  have := active.stack.fits 2
  have args : Link.AtPC text domain s (fuel+3) (start+515) t m := by
    apply hit.then_segment image (by decide)
    rw [code.args, active.sp, active.machine,
      show rv.plus (base v) 1559 = base v+1559 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 1560 = base v+1560 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (active.stack.fits _)]
    exact Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega))
      selector (Link.Reaches.tail _ _ _ _)
  have call := args.then_tail image (by decide) (Replay.direct_call code.call _)
  refine ⟨put t 1 (address (start+517)), _, ?_, rfl, rfl, ⟨rfl, code.room, rfl, room, ?_⟩, call⟩
  · unfold t
    iterate 4 refine ByteCaller.temp ?_ _ _ (by decide)
    exact active
  change base v+1560+16 ≤ 2^64
  omega

theorem absent (code : ReductionRead (loadLinked text 0) start byte source)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+517) w m)
    (active : ByteCaller domain v w pc m) (zero : w 10 = 0) :
    PolicyOp.Answer text domain s v pc m false := by
  have test := code.right w
  rw [if_pos zero] at test
  exact active.failed layout image (hit.then_tail image (by decide) test) zero

theorem resume (code : ReductionRead (loadLinked text 0) start byte source)
    (byteCode : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+517) w m)
    (active : ByteCaller domain v w pc m) (one : w 10 = 1) (mapped : Mapped domain 1648 (base v))
    (left : readLE m 8 (base v+16) = leftLen) (right : readLE m 8 (base v+1568) = rightLen)
    (flag : readLE m 1 (base v+1558) = flags.toNat) :
    if rightLen ≠ leftLen then PolicyOp.Answer text domain s v pc m false
    else ∃ u n, ByteCaller domain v u pc m ∧ u 10 = flags.toNat ∧
      Link.AtPC text domain s n (start+407) u m := by
  have test := code.right w
  rw [one, if_neg (by decide)] at test
  have next := hit.then_tail image (by decide) test
  let t := put (put w 10 rightLen) 11 leftLen
  have held : ByteCaller domain v t pc m :=
    (active.temp 10 _ (by decide)).temp 11 _ (by decide)
  have := active.stack.top
  have := active.stack.fits 2
  have size : Link.AtPC text domain s (fuel+4)
      (if rightLen ≠ leftLen then start+738 else start+521) t m := by
    apply next.then_segment image (k := 3) (by decide)
    rw [code.lengths, active.sp,
      show rv.plus (base v) 1568 = base v+1568 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) right ?_
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) left ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  split
  · rename_i mismatch
    rw [if_pos mismatch] at size
    exact DigitsCharge.reject byteCode layout image size held.toFrame
  rename_i equal
  rw [if_neg equal] at size
  refine ⟨_, fuel+6, held.temp 10 flags.toNat (by decide), rfl, ?_⟩
  apply size.then_segment image (k := 2) (by decide)
  rw [code.reload, held.sp,
    show rv.plus (base v) 1558 = base v+1558 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega))
    flag (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionRead
