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

private structure Markers (domain : Nat → Prop) (v : Registers) (pc : Nat) (b k : UInt8)
    (w : Registers) (a : RAM) : Prop extends Frame domain v pc w a where
  dst : w 9 = lo b
  rd : w 18 = v 12
  kind : w 12 = k.toNat
  mode : w 8 = v 11
  machine : w 19 = v 10

private theorem Markers.set (live : Markers domain v pc b k w a) (i x : Nat)
    (reg : i = 10 ∨ i = 11 ∨ i = 13) : Markers domain v pc b k (put w i x) a := by
  rcases reg with rfl | rfl | rfl <;>
    exact ⟨live.toFrame.write _ _ (by decide), live.dst, live.rd, live.kind, live.mode, live.machine⟩

private theorem Switch.last (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+477) w a)
    (live : Markers domain v pc b k w a) (two : w 10 = 2) :
    At text domain s v pc start b k a (if index rv k.toNat 24 < 12 then 144 else 482) := by
  have test := code.middle rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 12 = 12 by rfl] at test
  have keep (op : Alu) : Frame domain v pc (middleRegs op w) a := by
    unfold middleRegs
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact live.toFrame
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact ⟨_, _, keep rv, two, hit.then_tail image (by decide) test⟩
  rename_i ne
  rw [if_neg ne] at test
  have kind : rv.plus (w 12) 0 = k.toNat := by
    rw [live.kind]; exact Nat.mod_eq_of_lt (by have := k.toNat_lt; omega)
  have dest : SharedLive domain v pc b k (middleRegs rv w) a :=
    ⟨keep rv, live.dst, live.rd, kind, live.mode, live.machine⟩
  exact ⟨_, _, dest, True.intro, hit.then_tail image (by decide) test⟩

private theorem Switch.upper (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+474) w a)
    (live : Markers domain v pc b k w a) :
    At text domain s v pc start b k a (PackedPolicy.high k.toNat) := by
  have test := code.high rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 46 = 46 by rfl, show rv.plus 0 2 = 2 by rfl] at test
  have keep := (live.set 11 46 (by decide)).set 10 2 (by decide)
  unfold PackedPolicy.high
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact ⟨_, _, keep.toFrame, rfl, hit.then_tail image (by decide) test⟩
  rename_i ne
  rw [if_neg ne] at test
  exact code.last image (hit.then_tail image (by decide) test) keep rfl

private theorem Switch.bits (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+467) w a)
    (live : Markers domain v pc b k w a) (shift : w 10 = delta rv k.toNat 3) :
    At text domain s v pc start b k a
      (if marked rv (delta rv k.toNat 3) = 0 then PackedPolicy.high k.toNat else 144) := by
  have test := code.bit rv w
  dsimp only at test
  rw [shift] at test
  have keep (op : Alu) : Markers domain v pc b k (bitRegs op w) a := by
    unfold bitRegs
    iterate 4 refine Markers.set ?_ _ _ (by decide)
    exact live
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact code.upper image (hit.then_tail image (by decide) test) (keep rv)
  rename_i ne
  rw [if_neg ne] at test
  have step := hit.then_tail image (by decide) test
  have end_ := step.then_tail image (by decide) (code.marker rv _)
  exact ⟨_, _, (keep rv).toFrame.write 10 _ (by decide), rfl, end_⟩

theorem Switch.markers (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+463) w a)
    (live : Live domain v pc b k w a) :
    At text domain s v pc start b k a (reserved k.toNat) := by
  have test := code.small rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 18 = 18 by rfl] at test
  have keep (op : Alu) : Markers domain v pc b k (smallRegs op w) a := by
    unfold smallRegs
    iterate 3 refine Markers.set ?_ _ _ (by decide)
    exact ⟨live.toFrame, live.backup.1, live.backup.2, live.kind, live.mode, live.machine⟩
  unfold reserved
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact code.upper image (hit.then_tail image (by decide) test) (keep rv)
  rename_i ne
  rw [if_neg ne] at test
  have diff (op : Alu) : smallRegs op w 10 = delta op (w 12) 3 := rfl
  exact code.bits image (hit.then_tail image (by decide) test) (keep rv)
    (by rw [diff, live.kind])

end PackedPolicy

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
