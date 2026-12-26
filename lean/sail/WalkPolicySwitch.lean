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
    (hit : Link.AtPC text domain s fuel (start+413) w a)
    (live : Live domain v pc b k w a) (arg : w 10 = v 10) (fits : v 10 < 2^64) :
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
    exact code.markers image (hit.then_tail image (by decide) test) (keep rv) arg fits
  rename_i ne
  rw [if_neg ne] at test
  exact ⟨_, _, keep rv, arg, hit.then_tail image (by decide) test⟩

private theorem Switch.products (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+363) w a)
    (live : Live domain v pc b k w a) (arg : w 10 = v 10) (fits : v 10 < 2^64) :
    At text domain s v pc start b k a (PackedPolicy.product k.toNat) := by
  have test := code.product rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 176 = 176 by rfl] at test
  have keep := (live.set 12 (rv.mask k.toNat 240) (by decide)).set 15 176 (by decide)
  unfold PackedPolicy.product
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact code.banks image (hit.then_tail image (by decide) test) keep arg fits
  rename_i ne
  rw [if_neg ne] at test
  exact ⟨_, _, keep, arg, hit.then_tail image (by decide) test⟩

private theorem Switch.other (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+232) w a)
    (live : Live domain v pc b k w a) (arg : w 10 = v 10) (fits : v 10 < 2^64) :
    At text domain s v pc start b k a
      (if k.toNat = 12 then 366 else if k.toNat ≠ 0 then PackedPolicy.product k.toNat else 235) := by
  have test := code.wide rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 12 = 12 by rfl] at test
  have keep := live.set 12 12 (by decide)
  split
  · rename_i eq
    rw [if_pos eq] at test
    exact ⟨_, _, keep, arg, hit.then_tail image (by decide) test⟩
  rename_i ne
  rw [if_neg ne] at test
  have next := hit.then_tail image (by decide) test
  have scalar := code.scalar (put w 12 12)
  rw [keep.kind] at scalar
  split
  · rename_i nonzero
    rw [if_pos nonzero] at scalar
    exact code.products image (next.then_tail image (by decide) scalar) keep arg fits
  rename_i zero
  rw [if_neg zero] at scalar
  exact ⟨_, _, keep, arg, next.then_tail image (by decide) scalar⟩

private theorem Switch.loadKind (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+225) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (out : readLE a 1 (base v+40) = k.toNat) :
  Link.AtPC text domain s (fuel+7)
      (if delta rv k.toNat 22 < 2 then start+235 else start+232) (loaded rv w k.toNat) a := by
    have := h.top
    have := h.fits 2
    apply hit.then_segment image (by decide)
    rw [code.read, frame.sp, show rv.plus (base v) 40 = base v+40 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) out ?_
    dsimp only
    rw [show rv.plus 0 2 = 2 by rfl]
    split <;> exact Link.Reaches.tail _ _ _ _

private theorem loaded.fields (op : Alu) (frame : Frame domain v pc w a) (k : UInt8) :
    let t := loaded op w k.toNat
    Frame domain v pc t a ∧ t 8 = w 8 ∧ t 11 = op.plus (w 19) 0 ∧
      t 13 = k.toNat ∧ t 14 = op.plus (w 9) 0 ∧ t 18 = w 18 ∧
      t 10 = op.plus (w 18) 0 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold loaded
  iterate 6 refine Frame.write ?_ _ _ (by decide)
  exact frame

private theorem Switch.dispatch (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (head : Link.AtPC text domain s fuel
      (if delta rv k.toNat 22 < 2 then start+235 else start+232) w a)
    (live : Live domain v pc b k w a) (arg : w 10 = v 10) (fits : v 10 < 2^64) :
    At text domain s v pc start b k a (target k) := by
  rw [← route_eq, route]
  split
  · rename_i eq
    rw [if_pos eq] at head
    exact ⟨_, _, live, arg, head⟩
  rename_i ne
  rw [if_neg ne] at head
  exact code.other image head live arg fits

theorem Switch.run (code : Switch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+225) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (out : readLE a 1 (base v+40) = k.toNat) (dst : w 8 = lo b)
    (mode : w 9 = v 11) (machine : w 18 = v 10) (rd : w 19 = v 12) :
    At text domain s v pc start b k a (target k) := by
  have head := code.loadKind image hit frame h out
  obtain ⟨ready, low, reader, kind, flag, saved, ptr⟩ := loaded.fields rv frame k
  rw [rd] at reader
  rw [mode] at flag
  rw [machine] at ptr
  have live : Live domain v pc b k (loaded rv w k.toNat) a :=
    ⟨ready, low.trans dst, reader.trans (Nat.mod_eq_of_lt (h.fits 12)), kind,
      flag.trans (Nat.mod_eq_of_lt (h.fits 11)), saved.trans machine⟩
  have arg : loaded rv w k.toNat 10 = v 10 := ptr.trans (Nat.mod_eq_of_lt (h.fits 10))
  exact code.dispatch image head live arg (h.fits 10)

end PackedPolicy

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
