import WalkHashSplit

/-! Complete the packed HASH operand scan from the second switch
  through the field reader, selector skip and rs_walk_step return. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Hash

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte take fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b tag : UInt8}

theorem Reader.read (r : Reader text start site byte take) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel site u a)
    (frame : Frame domain v pc u a) (link : u 1 = address (start+161))
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rd : u 8 = v 12) (arg : u 10 = v 12) (out : u 11 = base v+56) (count : u 12 = base v+40) :
    OperandStep text domain s v pc p len m (selectors bs) := by
  obtain ⟨n, data, next⟩ := layout.push r.code.push r.leaf.toImage hit frame h same input
  let w := put u 2 (layout.bottom v)
  have setup := r.code.first rv w
  rw [Replay.direct_call r.code.field] at setup
  have call := next.then_tail r.leaf.toImage (by decide) setup
  have args : Nested layout domain v pc u m (put (first rv w) 1 (address (site+11)))
      (layout.saved v u a) := by
    unfold first
    iterate 5 refine Nested.write ?_ _ _ (by decide)
    exact n
  have := h.top
  have := h.fits 2
  have ptr : rv.plus (u 10) 0 = v 12 := by rw [arg]; exact Nat.mod_eq_of_lt (h.fits 12)
  have width : rv.plus (u 11) 0 = base v+56 := by rw [out]; exact Nat.mod_eq_of_lt (by omega)
  have dst : rv.plus (u 12) 0 = base v+40 := by rw [count]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨t, abi, live, status, back, rest⟩ := args.byte r.leaf call (next := site+11)
    rfl arg (at_fifteen n h) (layout.inner h (by decide) (by decide)) h data
  have test := r.code.test t
  cases bs with
  | nil =>
    have zero : t 10 = 0 := status
    rw [if_pos zero] at test
    exact r.reject h (back.then_tail r.leaf.toImage (by decide) test) live link zero
  | cons field tail =>
    have one : t 10 = 1 := status
    rw [if_neg (by omega)] at test
    exact r.split h (back.then_tail r.leaf.toImage (by decide) test) live link rd
      ((abi 8 rfl).trans dst) ((abi 9 rfl).trans ptr) ((abi 18 rfl).trans width)
      rest (read_store _ _ _ _ field.toNat_lt)

theorem Reader.run (r : Reader text start site byte take) :
    Parses text (start+155) bs (ReleaseHashFields.frame bs) := by
  intro domain s fuel pc p len v w a m hit frame h input same rd
  have setup := r.code.args rv w
  rw [Replay.direct_call r.code.call] at setup
  have call := hit.then_tail r.leaf.toImage (by decide) setup
  have live : Frame domain v pc (put (args rv w) 1 (address (start+161))) a := by
    unfold args
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have arg : rv.plus (w 12) 0 = v 12 := by rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have ptr : rv.plus (rv.plus (w 12) 0) 0 = v 12 := by rw [arg]; exact Nat.mod_eq_of_lt (h.fits 12)
  have := h.top
  have := h.fits 2
  apply selectors_frame
  refine r.read h call live rfl input same ptr arg ?_ ?_
  · change rv.plus (w 2) 56 = base v+56
    rw [frame.sp]; exact Nat.mod_eq_of_lt (by omega)
  change rv.plus (w 2) 40 = base v+40
  rw [frame.sp]; exact Nat.mod_eq_of_lt (by omega)

theorem Reader.rule (r : Reader text start site byte take)
    (family : b.toNat / 16 = 1) : Special text start b bs := by
  obtain ⟨loop, c, d, e, branch⟩ := no_control (b := b) (by rw [family]; decide)
  have ff := no_cf (b := b) (by rw [family]; decide)
  constructor
  · rw [handler, if_neg loop, if_neg ff, family]; rfl
  intro dir current depth
  have eq : ReleaseRange.physical dir current depth b bs = ReleaseHashFields.frame bs := by
    cases ok : ReleaseHashFields.frame bs <;>
      simp [ReleaseRange.physical, ReleaseControl.frame, family, c, d, e, branch, ok] <;> rfl
  rw [eq, family]
  exact r.run

end Hash

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
