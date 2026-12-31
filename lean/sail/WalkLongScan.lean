import WalkScalarScan

/-! Bind the scalar and two program forms to their packed POLICY call. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace LongSlice

open Slice

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site take fuel ptr : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {f x b d k : UInt8}

private theorem Long.read (r : Long text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel site u a)
    (frame : Frame domain v pc u a) (link : u 1 = address (start+377))
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rd : u 10 = v 12) (kind : u 11 = k.toNat) (dst : u 12 = base v+40)
    (nonnull : p ≠ 0) (go : PackedPolicy.target k = 313) :
    OperandStep text domain s v pc p len m (ReleaseControl.policy b k bs) := by
  obtain ⟨n, data, next⟩ := layout.push r.reader.code.push r.reader.leaf.toImage hit frame h
    same input
  let w := put u 2 (layout.bottom v)
  have branch := r.reader.code.form rv w
  dsimp only at branch
  have regs (op : Alu) : Nested layout domain v pc u m (Slice.select op w) (layout.saved v u a) := by
    unfold Slice.select
    iterate 4 refine Nested.write ?_ _ _ (by decide)
    exact n
  have out : rv.plus (u 12) 0 = base v+40 := by
    rw [dst]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  have choices : k = 0 ∨ k = 22 ∨ k = 23 :=
    (show ∀ i : Fin 256, PackedPolicy.target (UInt8.ofFin i) = 313 →
      UInt8.ofFin i = 0 ∨ UInt8.ofFin i = 22 ∨ UInt8.ofFin i = 23 by decide +kernel) k.toFin go
  rcases choices with rfl | rfl | rfl
  · have scalar : Slice.select rv w 11 ≠ Slice.select rv w 12 := by
      change rv.mask (u 11) 254 ≠ rv.plus 0 22
      rw [kind]; decide
    rw [if_pos scalar] at branch
    have mode : rv.plus (u 11) 0 = 0 := by rw [kind]; rfl
    exact r.scalarScan h (next.then_tail r.reader.leaf.toImage (by decide) branch)
      (regs rv) link data nonnull out mode rd
  all_goals
    have equal : Slice.select rv w 11 = Slice.select rv w 12 := by
      change rv.mask (u 11) 254 = rv.plus 0 22
      rw [kind]; decide
    rw [if_neg (fun ne => ne equal)] at branch
    have step := next.then_tail r.reader.leaf.toImage (by decide) branch
  · exact r.programScan (k := 22) h step (regs rv) link data nonnull out rd false
  exact r.programScan (k := 23) h step (regs rv) link data nonnull out rd true

theorem Long.run (r : Long text start site take)
    (h : Caller domain v pc p len) (atSlice : PackedPolicy.At text domain s v pc start b k a 313)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m) (scan : v 11 ≠ 0)
    (nonnull : p ≠ 0) (go : PackedPolicy.target k = 313) :
    OperandStep text domain s v pc p len m (ReleaseControl.policy b k bs) := by
  obtain ⟨_, w, live, _, hit⟩ := atSlice
  change PackedPolicy.Live domain v pc b k w a at live
  have test := r.entry.mode w
  rw [live.mode, if_neg scan] at test
  have setup := r.entry.setup rv w
  rw [Replay.direct_call r.entry.call] at setup
  have first := hit.then_tail r.reader.leaf.toImage (by decide) test
  have call := first.then_tail r.reader.leaf.toImage (by decide) setup
  have ready : Frame domain v pc (put (arguments rv w) 1 (address (start+377))) a := by
    unfold arguments
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact live.toFrame
  refine r.read h call ready rfl input same ?_ ?_ ?_ nonnull go
  · change rv.plus (w 11) 0 = v 12
    rw [live.rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  · change rv.plus (w 12) 0 = k.toNat
    rw [live.kind]; exact Nat.mod_eq_of_lt (by have := k.toNat_lt; omega)
  change rv.plus (w 2) 40 = base v+40
  rw [live.sp]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)

end LongSlice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
