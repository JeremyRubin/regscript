import WalkPolicyMask

/-! Reach the specialized POLICY handler with its physical selector,
  destination, caller frame, reader and machine arguments. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace PackedPolicy

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {text : List Nat} {a m : RAM} {b k : UInt8} {bs : List UInt8}

private theorem Switch.banks (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+562) w a)
    (live : Live domain v pc b k w a) (arg : w 10 = v 10) :
    At text domain s v pc start b k a (PackedPolicy.bank k.toNat) := by
  have test := code.bank rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 102 = 102 by rfl] at test
  have keep := live.range 64 102
  unfold PackedPolicy.bank
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact code.markers image (hit.then_tail image (by decide) test) keep
  rename_i ne
  rw [if_neg ne] at test
  exact ⟨_, _, keep, arg, hit.then_tail image (by decide) test⟩

private theorem Switch.products (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+381) w a)
    (live : Live domain v pc b k w a) (arg : w 10 = v 10) :
    At text domain s v pc start b k a (PackedPolicy.product k.toNat) := by
  have test := code.product rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 176 = 176 by rfl] at test
  have keep := (live.set 11 (rv.mask k.toNat 240) (by decide)).set 12 176 (by decide)
  unfold PackedPolicy.product
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact code.banks image (hit.then_tail image (by decide) test) keep arg
  rename_i ne
  rw [if_neg ne] at test
  exact ⟨_, _, keep, arg, hit.then_tail image (by decide) test⟩

private theorem Switch.other (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+379) w a)
    (live : Live domain v pc b k w a) (arg : w 10 = v 10) :
    At text domain s v pc start b k a
      (if k.toNat = 12 then 384 else PackedPolicy.product k.toNat) := by
  have test := code.wide rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 12 = 12 by rfl] at test
  have keep := live.set 11 12 (by decide)
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact ⟨_, _, keep, arg, hit.then_tail image (by decide) test⟩
  rename_i ne
  rw [if_neg ne] at test
  exact code.products image (hit.then_tail image (by decide) test) keep arg

private theorem Switch.afterProgram (code : Switch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+256) w a)
    (live : Live domain v pc b k w a) (arg : w 10 = v 10) :
    At text domain s v pc start b k a
      (if extensionKind k then 258 else PackedPolicy.product k.toNat) := by
  have test := code.extension rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 50 = 50 by rfl] at test
  have keep := live.set 11 50 (by decide)
  split
  · rename_i ext
    rw [if_neg (fun ne => ne (congrArg UInt8.toNat ext))] at test
    exact ⟨_, _, keep, arg, hit.then_tail image (by decide) test⟩
  rename_i ne
  rw [if_pos (show k.toNat ≠ 50 from fun eq => ne (UInt8.toNat_inj.mp eq))] at test
  exact code.products image (hit.then_tail image (by decide) test) keep arg

theorem Switch.loadKind (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+248) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (out : readLE a 1 (base v+16) = k.toNat) (dst : w 18 = lo b)
    (mode : w 8 = v 11) (machine : w 19 = v 10) (rd : w 9 = v 12) :
    At text domain s v pc start b k a (if extensionKind k then 258 else target k) := by
  let t := classify rv w k.toNat
  have ready : Frame domain v pc t a := by
    unfold t classify
    iterate 2 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have guard : Link.AtPC text domain s (fuel+3)
      (if rv.signedKey 21 ≥ rv.signedKey k.toNat then start+376 else start+251) t a := by
    have := h.top
    have := h.room
    have := h.fits 2
    apply hit.then_segment image (by decide)
    rw [code.read, frame.sp,
      show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) out ?_
    dsimp only
    rw [show rv.plus 0 21 = 21 by rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have dest : rv.plus (w 18) 0 = lo b := by
    rw [dst]
    exact Nat.mod_eq_of_lt ((show ∀ j : Fin 256, lo (UInt8.ofFin j) < 2^64 by decide +kernel) b.toFin)
  have arg : rv.plus (w 19) 0 = v 10 := by rw [machine]; exact Nat.mod_eq_of_lt (h.fits 10)
  have live : Live domain v pc b k (loaded rv t) a :=
    ⟨(ready.write 10 _ (by decide)).write 13 _ (by decide), dest, rd, rfl, mode, machine, dst⟩
  rw [← route_eq, route]
  by_cases small : rv.signedKey 21 ≥ rv.signedKey k.toNat
  · have ordinary : ¬ extensionKind k := by rintro rfl; contradiction
    rw [if_pos small] at guard
    rw [if_neg ordinary, if_pos small]
    have test := code.low rv t
    dsimp only at test
    rw [show t 14 = k.toNat from rfl] at test
    split
    · rename_i eq
      rw [if_pos eq] at test
      exact ⟨_, _, live, arg, guard.then_tail image (by decide) test⟩
    rename_i ne
    rw [if_neg ne] at test
    exact code.other image (guard.then_tail image (by decide) test) live arg
  rw [if_neg small] at guard ⊢
  have test := code.program rv t
  dsimp only at test
  rw [show t 14 = k.toNat from rfl, show rv.plus 0 2 = 2 by rfl] at test
  have keep : Live domain v pc b k (loaded rv (rangeRegs rv t 22 2)) a := by
    refine ⟨?_, dest, rd, rfl, mode, machine, dst⟩
    unfold loaded rangeRegs
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact ready
  by_cases program : delta rv k.toNat 22 < 2
  · have ordinary : ¬ extensionKind k := by rintro rfl; contradiction
    rw [if_neg ordinary, if_pos program]
    rw [if_pos program] at test
    exact ⟨_, _, keep, arg, guard.then_tail image (by decide) test⟩
  rw [if_neg program] at test ⊢
  exact code.afterProgram image (guard.then_tail image (by decide) test) keep arg

theorem Switch.run (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+248) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (out : readLE a 1 (base v+16) = k.toNat) (dst : w 18 = lo b)
    (mode : w 8 = v 11) (machine : w 19 = v 10) (rd : w 9 = v 12)
    (other : ¬ extensionKind k) :
    At text domain s v pc start b k a (target k) := by
  have step := code.loadKind image hit frame h out dst mode machine rd
  rw [if_neg other] at step
  exact step

end PackedPolicy

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
