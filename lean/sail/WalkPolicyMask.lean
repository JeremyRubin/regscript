import WalkPolicyRoutes

/-! The compiled range tests are evaluated in branch order.
  Only the marker exit needs an explicit value in a0. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace PackedPolicy

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {text : List Nat} {a m : RAM} {b k : UInt8} {bs : List UInt8}

private theorem Switch.range {i j lo width dest : Nat} (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start + i) w a)
    (live : Live domain v pc b k w a) (two : w 10 = 2)
    (test : runSegment (loadLinked text 0) rv 3 (start + i) w =
      let t := rangeRegs rv w lo width
      if delta rv (w 14) lo < width then .tail (address (start+154)) t
      else .tail (address (start + j)) t)
    (next : ∀ {fuel w}, Link.AtPC text domain s fuel (start + j) w a →
      Live domain v pc b k w a → w 10 = 2 → At text domain s v pc start b k a dest) :
    At text domain s v pc start b k a (if delta rv k.toNat lo < width then 154 else dest) := by
  have keep := live.range lo width
  dsimp only at test
  rw [live.kind] at test
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact ⟨_, _, keep, two, hit.then_tail image (by decide) test⟩
  rename_i ne
  rw [if_neg ne] at test
  exact next (hit.then_tail image (by decide) test) keep two

private theorem Switch.upper (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+616) w a)
    (live : Live domain v pc b k w a) (two : w 10 = 2) :
    At text domain s v pc start b k a (PackedPolicy.high k.toNat) := by
  have test := code.high rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 43 = 43 by rfl] at test
  have keep := live.set 11 43 (by decide)
  unfold PackedPolicy.high
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact ⟨_, _, keep, two, hit.then_tail image (by decide) test⟩
  rename_i ne
  rw [if_neg ne] at test
  refine Switch.range (j := 621) image (hit.then_tail image (by decide) test) keep two
    (code.middle rv _) ?_
  intro fuel w hit live two
  exact ⟨_, w, live, two, hit⟩

theorem Switch.markers (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+606) w a)
    (live : Live domain v pc b k w a) :
    At text domain s v pc start b k a (reserved k.toNat) := by
  have test := code.small rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 12 = 12 by rfl] at test
  have keep := (live.range 24 12).set 10 (rv.plus 0 2) (by decide)
  unfold reserved
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact ⟨_, _, keep, rfl, hit.then_tail image (by decide) test⟩
  rename_i ne
  rw [if_neg ne] at test
  refine Switch.range (j := 613) image (hit.then_tail image (by decide) test) keep rfl
    (code.second rv _) ?_
  intro fuel w hit live two
  exact Switch.range (j := 616) image hit live two (code.third rv _) (code.upper image)

end PackedPolicy

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
