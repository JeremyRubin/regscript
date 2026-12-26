import WalkPolicyRoutes

/-! The compiled range tests and mask are evaluated in branch order.
  Only the marker exit needs an explicit value in a0. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace PackedPolicy

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {text : List Nat} {a m : RAM} {b k : UInt8} {bs : List UInt8}

private theorem Switch.last (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+462) w a)
    (live : Live domain v pc b k w a) (arg : w 12 = v 10) (two : w 10 = 2) :
    At text domain s v pc start b k a (if index rv k.toNat 24 < 12 then 437 else 466) := by
  have test := code.middle rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 12 = 12 by rfl] at test
  have keep (op : Alu) : Live domain v pc b k (middleRegs op w) a := by
    unfold middleRegs
    iterate 3 refine Live.set ?_ _ _ (by decide)
    exact live
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact ⟨_, _, keep rv, two, hit.then_tail image (by decide) test⟩
  rename_i ne
  rw [if_neg ne] at test
  exact ⟨_, _, keep rv, arg, hit.then_tail image (by decide) test⟩

private theorem Switch.upper (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+459) w a)
    (live : Live domain v pc b k w a) (arg : w 12 = v 10) :
    At text domain s v pc start b k a (PackedPolicy.high k.toNat) := by
  have test := code.high rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 46 = 46 by rfl, show rv.plus 0 2 = 2 by rfl] at test
  have keep := (live.set 15 46 (by decide)).set 10 2 (by decide)
  unfold PackedPolicy.high
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact ⟨_, _, keep, rfl, hit.then_tail image (by decide) test⟩
  rename_i ne
  rw [if_neg ne] at test
  exact code.last image (hit.then_tail image (by decide) test) keep arg rfl

private theorem Switch.bits (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+452) w a)
    (live : Live domain v pc b k w a) (arg : w 12 = v 10) (shift : w 10 = delta rv k.toNat 3) :
    At text domain s v pc start b k a
      (if marked rv (delta rv k.toNat 3) = 0 then PackedPolicy.high k.toNat else 437) := by
  have test := code.bit rv w
  dsimp only at test
  rw [shift] at test
  have keep (op : Alu) : Live domain v pc b k (bitRegs op w) a := by
    unfold bitRegs
    iterate 4 refine Live.set ?_ _ _ (by decide)
    exact live
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact code.upper image (hit.then_tail image (by decide) test) (keep rv) arg
  rename_i ne
  rw [if_neg ne] at test
  have step := hit.then_tail image (by decide) test
  have end_ := step.then_tail image (by decide) (code.marker rv _)
  exact ⟨_, _, (keep rv).set 10 _ (by decide), rfl, end_⟩

theorem Switch.markers (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+447) w a)
    (live : Live domain v pc b k w a) (machine : w 10 = v 10) (fits : v 10 < 2^64) :
    At text domain s v pc start b k a (reserved k.toNat) := by
  have test := code.small rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 18 = 18 by rfl] at test
  have keep (op : Alu) : Live domain v pc b k (smallRegs op w) a := by
    unfold smallRegs
    iterate 4 refine Live.set ?_ _ _ (by decide)
    exact live
  have arg : smallRegs rv w 12 = v 10 := by
    change rv.plus (w 10) 0 = v 10
    rw [machine]; exact Nat.mod_eq_of_lt fits
  unfold reserved
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact code.upper image (hit.then_tail image (by decide) test) (keep rv) arg
  rename_i ne
  rw [if_neg ne] at test
  have diff (op : Alu) : smallRegs op w 10 = delta op (w 13) 3 := rfl
  exact code.bits image (hit.then_tail image (by decide) test) (keep rv) arg
    (by rw [diff, live.kind])

end PackedPolicy

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
