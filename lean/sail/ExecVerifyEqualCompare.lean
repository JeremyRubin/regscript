import ExecVerifyEqualCompareCharge
import ExecPolicyPairEqualFinish

/-! VERIFY_EQUAL returns false for different lengths and true for two
  empty spans. For equal nonzero lengths it observes only whether
  memcmp returned zero. The source spans may overlap. -/
namespace RegScript.RV64.SailProof.BaseOp.EqualCompare

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge
open WalkBatch (receipt bodyCost receipt_outside)

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel byte p q : Nat} {work : Work} {xs ys : List UInt8}

private theorem resume (code : EqualCompare (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (frame : Frame domain v w pc m)
    (ready : Ready s t (ptr (start+306))) (mem : Covers s m domain)
    (same : Restores w t) (equal : t 10 = 0 ↔ xs = ys) :
    PolicyOp.Answer text domain s v pc m (xs == ys) := by
  have run : Link.AtPC text domain s 2 (start+423) (put t 10 (rv.ltU (t 10) 1)) m := by
    apply image.segment (by decide) ready mem
    rw [code.result]
    exact Link.Reaches.tail _ _ _ _
  have held : Frame domain v t pc m :=
    ⟨frame.stack, (same 2 (by decide) rfl).trans frame.sp,
      fun i quiet sp outside => (same i (by rintro rfl; exact outside (by decide)) quiet).trans
        (frame.fixed i quiet sp outside), frame.stored⟩
  obtain ⟨u, kept, bit, done⟩ := (held.put 10 _ (by decide)).finish layout image run
  refine ⟨_, u, kept, bit.trans ?_, done⟩
  change sltu (t 10) 1 = _
  by_cases eq : xs = ys
  · rw [equal.mpr eq, eq, beq_self_eq_true]
    rfl
  rw [beq_eq_false_iff_ne.mpr eq, sltu, if_neg (by have := mt equal.mp eq; omega)]
  rfl

private theorem compare (code : EqualCompare (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+301) w m)
    (frame : Frame domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (first : readLE m 8 (base v+536) = p) (second : readLE m 8 (base v+16) = q)
    (x : SourceOp.Borrow domain m p xs) (y : SourceOp.Borrow domain m q ys)
    (size : w 12 = xs.length) (lengths : xs.length = ys.length) :
    Link.ThroughMemory text domain
      (fun back => PolicyOp.Answer text domain back v pc m (xs == ys)) s := by
  have test := code.empty w
  rw [size] at test
  by_cases zero : xs.length = 0
  · rw [if_pos zero] at test
    have next := (hit.then_tail image (by decide) test).then_tail image (by decide) (code.matchEmpty rv w)
    obtain ⟨u, kept, bit, done⟩ := (frame.put 10 _ (by decide)).finish layout image next
    rw [List.length_eq_zero_iff.mp zero, List.length_eq_zero_iff.mp (lengths.symm.trans zero)]
    exact .done ⟨_, u, kept, bit, done⟩
  rw [if_neg zero] at test
  have next := hit.then_tail image (by decide) test
  have := frame.stack.top
  have := frame.stack.fits 2
  let r := put (put w 10 p) 11 q
  have args : Link.AtPC text domain s (fuel+3) (start+304) r m := by
    apply next.then_segment image (k := 2) (by decide)
    rw [code.args, frame.sp,
      show rv.plus (base v) 536 = base v+536 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) first ?_
    exact Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) second
      (Link.Reaches.tail _ _ _ _)
  let u := put r 1 (address (start+306))
  have call : Link.AtPC text domain s (fuel+5) 49155 u m :=
    args.then_tail image (by decide) (Replay.direct_call code.target _)
  have held : Frame domain v u pc m :=
    ((frame.put 10 p (by decide)).put 11 q (by decide)).put 1 _ (by decide)
  have n : u 12 = xs.length := size
  have abi : Link.CompareCall domain u (start+306) := by
    refine ⟨rfl, by rw [n]; exact zero, ?_, ?_, ?_, ?_⟩
    · rw [n]; exact Nat.le_of_lt x.room
    · rw [n]; exact x.mapped
    · rw [n, lengths]; exact Nat.le_of_lt y.room
    rw [n, lengths]; exact y.mapped
  refine .compare call abi ?_
  intro back t ready mem same result
  have equal := result.equal
  rw [n] at equal
  exact .done (code.resume layout image held ready mem same
    (equal.trans (PolicyOp.Pair.sameBytes x y lengths)))

theorem run (code : EqualCompare (loadLinked text 0) start)
    (byteCode : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+286) w m)
    (active : EqualActive domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (data : PolicyOp.VerifyMachine domain v m work)
    (first : readLE m 8 (base v+536) = p) (left : readLE m 8 (base v+544) = xs.length)
    (second : readLE m 8 (base v+16) = q) (right : readLE m 8 (base v+24) = ys.length)
    (x : SourceOp.Borrow domain m p xs) (y : SourceOp.Borrow domain m q ys)
    (cx : SourceOp.MeterClear (v 10) p xs.length) (cy : SourceOp.MeterClear (v 10) q ys.length)
    (limit : max xs.length ys.length ≤ 520) :
    let fee := VM.units (max xs.length ys.length)
    if work.remaining.toNat < fee then PolicyOp.Answer text domain s v pc m false
    else Link.ThroughMemory text domain (fun back =>
      PolicyOp.Answer text domain back v pc (receipt v m (bodyCost work fee)) (xs == ys)) s := by
  have step := code.charge byteCode layout image hit active mapped data left right limit
  dsimp only at step ⊢
  split
  · rename_i short
    rw [if_pos short] at step
    exact step
  rename_i enough
  rw [if_neg enough] at step
  obtain ⟨_, _, held, size, next⟩ := step
  by_cases unequal : xs.length ≠ ys.length
  · rw [if_pos unequal] at next
    rw [beq_eq_false_iff_ne.mpr (show xs ≠ ys from fun e => unequal (congrArg List.length e))]
    exact .done (DigitsCharge.reject byteCode layout image next held)
  rw [if_neg unequal] at next
  have := active.stack.top
  have := data.above
  unfold SourceOp.MeterClear at cx cy
  refine code.compare layout image next held mapped (read_same _ _ ?_ |>.trans first)
    (read_same _ _ ?_ |>.trans second) (x.keep ?_) (y.keep ?_) size (by omega)
  all_goals intros; exact receipt_outside _ _ _ _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.EqualCompare
