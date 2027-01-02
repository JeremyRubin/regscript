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
    (hit : Link.AtPC text domain s fuel (start+454) w a)
    (live : Live domain v pc b k w a) (arg : w 10 = v 10) :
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
  exact ⟨_, _, keep rv, arg, hit.then_tail image (by decide) test⟩

private theorem Switch.products (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+412) w a)
    (live : Live domain v pc b k w a) (arg : w 10 = v 10) :
    At text domain s v pc start b k a (PackedPolicy.product k.toNat) := by
  have test := code.product rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 176 = 176 by rfl] at test
  have keep := (live.set 15 (rv.mask k.toNat 240) (by decide)).set 16 176 (by decide)
  unfold PackedPolicy.product
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact code.banks image (hit.then_tail image (by decide) test) keep arg
  rename_i ne
  rw [if_neg ne] at test
  exact ⟨_, _, keep, arg, hit.then_tail image (by decide) test⟩

private theorem Switch.other (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+318) w a)
    (live : Live domain v pc b k w a) (arg : w 10 = v 10) :
    At text domain s v pc start b k a
      (if k.toNat = 12 then 415 else if k.toNat ≠ 0 then PackedPolicy.product k.toNat else 321) := by
  have test := code.wide rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 12 = 12 by rfl] at test
  have keep := live.set 15 12 (by decide)
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact ⟨_, _, keep, arg, hit.then_tail image (by decide) test⟩
  rename_i ne
  rw [if_neg ne] at test
  have next := hit.then_tail image (by decide) test
  have scalar := code.scalar (put w 15 12)
  rw [keep.kind] at scalar
  split
  · rename_i nonzero
    rw [if_pos nonzero] at scalar
    exact code.products image (next.then_tail image (by decide) scalar) keep arg
  rename_i zero
  rw [if_neg zero] at scalar
  exact ⟨_, _, keep, arg, next.then_tail image (by decide) scalar⟩

theorem Switch.loadKind (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+252) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (out : readLE a 1 (base v+24) = k.toNat) :
    Frame domain v pc (classify rv w k.toNat) a ∧
    Link.AtPC text domain s (fuel+4)
      (if extensionKind k then start+256 else start+311) (classify rv w k.toNat) a := by
  constructor
  · unfold classify
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have := h.top
  have := h.room
  have := h.fits 2
  apply hit.then_segment image (by decide)
  rw [code.read, frame.sp,
    show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) out ?_
  dsimp only
  have test : rv.mask k.toNat 253 ≠ rv.plus 0 48 ↔ ¬ extensionKind k :=
    (show ∀ j : Fin 256, rv.mask j.val 253 ≠ rv.plus 0 48 ↔
      ¬ extensionKind (UInt8.ofFin j) by unfold extensionKind; decide +kernel) k.toFin
  by_cases ext : extensionKind k
  · rw [if_neg (fun e => test.mp e ext), if_pos ext]; exact Link.Reaches.tail _ _ _ _
  rw [if_pos (test.mpr ext), if_neg ext]; exact Link.Reaches.tail _ _ _ _

private theorem Switch.dispatch (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (head : Link.AtPC text domain s fuel
      (if delta rv k.toNat 22 < 2 then start+321 else start+318) w a)
    (live : Live domain v pc b k w a) (arg : w 10 = v 10) :
    At text domain s v pc start b k a (target k) := by
  rw [← route_eq, route]
  split
  · rename_i eq
    rw [if_pos eq] at head
    exact ⟨_, _, live, arg, head⟩
  rename_i ne
  rw [if_neg ne] at head
  exact code.other image head live arg

theorem Switch.run (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+252) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (out : readLE a 1 (base v+24) = k.toNat) (dst : w 9 = lo b)
    (mode : w 8 = v 11) (machine : w 19 = v 10) (rd : w 18 = v 12)
    (other : ¬ (k = 0x30 ∨ k = 0x32)) :
    At text domain s v pc start b k a (target k) := by
  obtain ⟨kept, guard⟩ := code.loadKind image hit frame h out
  rw [if_neg (show ¬ extensionKind k from other)] at guard
  let t := classify rv w k.toNat
  have test := code.ordinary rv t
  dsimp only at test
  rw [show t 12 = k.toNat from rfl, show rv.plus 0 2 = 2 by rfl] at test
  have head : Link.AtPC text domain s (fuel+4+7)
      (if delta rv k.toNat 22 < 2 then start+321 else start+318) (loaded rv t) a := by
    split
    · rename_i eq
      rw [if_pos eq] at test
      exact guard.then_tail image (by decide) test
    rename_i ne
    rw [if_neg ne] at test
    exact guard.then_tail image (by decide) test
  have ready : Frame domain v pc (loaded rv t) a := by
    unfold loaded
    iterate 6 refine Frame.write ?_ _ _ (by decide)
    exact kept
  have dest : rv.plus (w 9) 0 = lo b := by
    rw [dst]
    exact Nat.mod_eq_of_lt ((show ∀ j : Fin 256, lo (UInt8.ofFin j) < 2^64 by decide +kernel) b.toFin)
  have reader : rv.plus (w 18) 0 = v 12 := by rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have flag : rv.plus (w 8) 0 = v 11 := by rw [mode]; exact Nat.mod_eq_of_lt (h.fits 11)
  have arg : rv.plus (w 19) 0 = v 10 := by rw [machine]; exact Nat.mod_eq_of_lt (h.fits 10)
  have live : Live domain v pc b k (loaded rv t) a :=
    ⟨ready, dest, reader, rfl, mode, flag, machine, dst, rd⟩
  exact code.dispatch image head live arg

end PackedPolicy

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
