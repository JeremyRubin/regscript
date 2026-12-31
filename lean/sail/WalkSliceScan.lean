import WalkSliceInfer

/-! Compose the short-form call, non-null borrowed span and both
  returns. A truncated operand reaches INVALID before any field loads. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Slice

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site take fuel ptr : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {f x b : UInt8}

theorem Reader.borrow (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+43) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+377))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+40) (short : w 9 = 48)
    (rd : w 10 = v 12) (nonnull : p ≠ 0) :
    OperandStep text domain s v pc p len m (ReleaseSliceFields.frame .short [] bs) := by
  have setup := r.code.span rv w
  rw [Replay.direct_call r.code.borrow] at setup
  have call := hit.then_tail r.leaf.toImage (by decide) setup
  have args : Nested layout domain v pc u m (put (spanArgs rv w) 1 (address (site+49))) a := by
    unfold spanArgs
    iterate 5 refine Nested.write ?_ _ _ (by decide)
    exact n
  have size : put (spanArgs rv w) 1 (address (site+49)) 11 = 3 := by
    have val (op : Alu) : put (spanArgs op w) 1 (address (site+49)) 11 =
        op.plus (op.ltU 0 (op.plus (w 9) (2^64-48))) 3 := rfl
    rw [val, short]; rfl
  have := layout.top h
  have := h.top
  have := h.fits 2
  have : layout.size = 48 := rfl
  have slot : rv.plus (w 2) 8 = layout.bottom v+8 := by
    rw [n.sp]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨t, abi, out⟩ := args.borrow r.leaf call (next := site+49) (k := 3)
    (dst := layout.bottom v+8) rfl rd size slot
    (layout.inner h (by decide) (by decide)) h input nonnull (by decide) (by omega)
  have test := r.code.test t
  by_cases good : 3 ≤ bs.length
  · rw [if_pos good] at out
    obtain ⟨one, live, back, rest, borrowed⟩ := out
    rw [if_neg (by omega)] at test
    have next := back.then_tail r.leaf.toImage (by decide) test
    match bs with
    | [] | [_] | [_,_] => simp at good
    | f::x::b::bs =>
      obtain ⟨_, _, active, target, mode, width, field, data, ready⟩ :=
        r.inferWidth h next live ((abi 8 rfl).trans dst) borrowed (by decide)
      exact r.first h ready active link rest target (mode.trans ((abi 9 rfl).trans short))
        width field data borrowed
  rw [if_neg good] at out
  rw [if_pos out.1] at test
  have fail := out.2.then_tail r.leaf.toImage (by decide) test
  have last := fail.then_tail r.leaf.toImage (by decide) (r.code.fail rv t)
  rw [ReleaseSliceFields.scan_eq, if_neg (show ¬ ReleaseSliceFields.size .short ≤ bs.length from good)]
  apply r.finish h last ((args.resume abi).write 11 _ (by decide)) link r.code.back
  rw [ScanResult, put, if_pos rfl]
  decide +kernel

theorem Reader.read (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel site u a)
    (frame : Frame domain v pc u a) (link : u 1 = address (start+377))
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rd : u 10 = v 12) (form : u 11 = 48) (dst : u 12 = base v+40) (nonnull : p ≠ 0) :
    OperandStep text domain s v pc p len m (ReleaseSliceFields.frame .short [] bs) := by
  obtain ⟨n, data, next⟩ := layout.push r.code.push r.leaf.toImage hit frame h same input
  let w := put u 2 (layout.bottom v)
  have branch := r.code.form rv w
  have short : select rv w 11 ≠ select rv w 12 := by
    change rv.mask (u 11) 254 ≠ rv.plus 0 22
    rw [form]; decide
  dsimp only at branch
  rw [if_pos short] at branch
  have step := next.then_tail r.leaf.toImage (by decide) branch
  have regs (op : Alu) : Nested layout domain v pc u m (select op w) (layout.saved v u a) := by
    unfold select
    iterate 4 refine Nested.write ?_ _ _ (by decide)
    exact n
  have out : rv.plus (u 12) 0 = base v+40 := by
    rw [dst]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  have op : rv.plus (u 11) 0 = 48 := by rw [form]; rfl
  exact r.borrow h step (regs rv) link data out op rd nonnull

theorem Reader.run (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+372) w a)
    (frame : Frame domain v pc w a) (input : OperandReader (v 12) p len a bs)
    (same : Outside v a m) (rd : w 12 = v 12) (nonnull : p ≠ 0) :
    OperandStep text domain s v pc p len m (ReleaseSliceFields.frame .short [] bs) := by
  have setup := r.code.args rv w
  rw [Replay.direct_call r.code.call] at setup
  have call := hit.then_tail r.leaf.toImage (by decide) setup
  have live : Frame domain v pc (put (args rv w) 1 (address (start+377))) a := by
    unfold args
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact frame
  refine r.read h call live rfl input same ?_ rfl ?_ nonnull
  · change rv.plus (w 12) 0 = v 12
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  change rv.plus (w 2) 40 = base v+40
  rw [frame.sp]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)

theorem physical (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (family : b.toNat / 16 = 3) :
    ReleaseRange.physical ReleaseControl.frame dir current depth b bs = ReleaseSliceFields.frame .short [] bs := by
  obtain ⟨_, c, d, e, branch⟩ := no_control (b := b) (by rw [family]; decide)
  cases ok : ReleaseSliceFields.frame .short [] bs <;>
    simp [ReleaseRange.physical, ReleaseControl.frame, family, c, d, e, branch, ok] <;> rfl

end Slice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
