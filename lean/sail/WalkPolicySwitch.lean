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
    (hit : Link.AtPC text domain s fuel (start+524) w a)
    (live : Live domain v pc b k w a) :
    At text domain s v pc start b k a (PackedPolicy.bank k.toNat) := by
  have test := code.bank rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 102 = 102 by rfl] at test
  have keep (op : Alu) : Live domain v pc b k (bankRegs op w) a := by
    unfold bankRegs
    iterate 3 refine Live.set ?_ _ _ (by decide)
    exact live
  unfold PackedPolicy.bank
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact code.markers image (hit.then_tail image (by decide) test) (keep rv)
  rename_i ne
  rw [if_neg ne] at test
  exact ⟨_, _, keep rv, by simp, hit.then_tail image (by decide) test⟩

private theorem Switch.products (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+451) w a)
    (live : Live domain v pc b k w a) :
    At text domain s v pc start b k a (PackedPolicy.product k.toNat) := by
  have test := code.product rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 176 = 176 by rfl] at test
  have keep := (live.set 12 (rv.mask k.toNat 240) (by decide)).set 15 176 (by decide)
  unfold PackedPolicy.product
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact code.banks image (hit.then_tail image (by decide) test) keep
  rename_i ne
  rw [if_neg ne] at test
  exact ⟨_, _, keep, by simp, hit.then_tail image (by decide) test⟩

private theorem Switch.other (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+283) w a)
    (live : Live domain v pc b k w a) :
    At text domain s v pc start b k a
      (if k.toNat = 12 then 454 else if k.toNat ≠ 0 then PackedPolicy.product k.toNat else 286) := by
  have test := code.wide rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 12 = 12 by rfl] at test
  have keep := live.set 12 12 (by decide)
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact ⟨_, _, keep, by simp, hit.then_tail image (by decide) test⟩
  rename_i ne
  rw [if_neg ne] at test
  have next := hit.then_tail image (by decide) test
  have scalar := code.scalar (put w 12 12)
  rw [keep.kind] at scalar
  split
  · rename_i nonzero
    rw [if_pos nonzero] at scalar
    exact code.products image (next.then_tail image (by decide) scalar) keep
  rename_i zero
  rw [if_neg zero] at scalar
  exact ⟨_, _, keep, by simp, next.then_tail image (by decide) scalar⟩

theorem Switch.run (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+277) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (out : readLE a 1 (base v+8) = k.toNat) (dst : w 8 = lo b)
    (mode : w 9 = v 11) (machine : w 18 = v 10) (rd : w 19 = v 12) :
    At text domain s v pc start b k a (target k) := by
  have head : Link.AtPC text domain s (fuel+6)
      (if delta rv k.toNat 22 < 2 then start+286 else start+283) (loaded rv w k.toNat) a := by
    have := h.top
    have := h.fits 2
    apply hit.then_segment image (by decide)
    rw [code.read, frame.sp, show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) out ?_
    dsimp only
    rw [show rv.plus 0 2 = 2 by rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have live : Live domain v pc b k (loaded rv w k.toNat) a := by
    refine ⟨?_, dst, ?_, rfl, ?_, machine⟩
    · unfold loaded
      iterate 5 refine Frame.write ?_ _ _ (by decide)
      exact frame
    · change rv.plus (w 19) 0 = v 12
      rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
    change rv.plus (w 9) 0 = v 11
    rw [mode]; exact Nat.mod_eq_of_lt (h.fits 11)
  rw [← route_eq, route]
  split
  · rename_i eq
    rw [if_pos eq] at head
    exact ⟨_, _, live, by simp, head⟩
  rename_i ne
  rw [if_neg ne] at head
  exact code.other image head live

end PackedPolicy

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
