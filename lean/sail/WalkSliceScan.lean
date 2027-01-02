import WalkSliceCompact
import RegScript.Extensions.Packing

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

def frame (bs : List UInt8) :=
  if Extensions.Packing.sliceTag (bs.headD 0) then Wire.fixed 2 bs
  else ReleaseSliceFields.frame .short [] bs

private theorem Reader.borrow (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+88) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+518))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24) (short : w 9 = 48)
    (rd : w 10 = v 12) (nonnull : p ≠ 0) (size : w 11 = 3) :
    OperandStep text domain s v pc p len m (ReleaseSliceFields.frame .short [] bs) := by
  have setup := r.code.span rv w
  rw [Replay.direct_call r.code.borrow] at setup
  have call := hit.then_tail r.leaf.toImage (by decide) setup
  have args : Nested layout domain v pc u m (put (spanArgs rv w) 1 (address (site+91))) a := by
    unfold spanArgs
    iterate 2 refine Nested.write ?_ _ _ (by decide)
    exact n
  have := layout.top h
  have := h.top
  have := h.fits 2
  have : layout.size = 48 := rfl
  have slot : rv.plus (w 2) 8 = layout.bottom v+8 := by
    rw [n.sp]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨t, abi, out⟩ := args.borrow r.leaf call (next := site+91) (k := 3)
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

theorem tag_iff (f : UInt8) :
    Extensions.Packing.sliceTag f = true ↔
    rv.mask f.toNat 15 = rv.plus 0 15 ∧ rv.mask f.toNat 176 ≠ rv.plus 0 128 :=
  (show ∀ i : Fin 256, Extensions.Packing.sliceTag (UInt8.ofFin i) = true ↔
      rv.mask i.val 15 = rv.plus 0 15 ∧ rv.mask i.val 176 ≠ rv.plus 0 128 by
    decide +kernel) f.toFin

private theorem Reader.peek (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+49) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+518))
    (input : OperandReader (v 12) p len a (f::bs)) (dst : w 8 = base v+24)
    (short : w 9 = 48) (rd : w 10 = v 12) (size : w 11 = 3)
    (pos : w 12 = len-(f::bs).length) (nonnull : p ≠ 0) :
    OperandStep text domain s v pc p len m (frame (f::bs)) := by
  let t := tagRegs rv w p f.toNat
  have regs : Nested layout domain v pc u m t a := by
    unfold t tagRegs
    iterate 5 refine Nested.write ?_ _ _ (by decide)
    exact n
  have next : Link.AtPC text domain s (fuel+6)
      (if t 13 ≠ t 14 then site+88 else site+55) t a := by
    have := input.remaining
    have := input.range
    have := input.room
    have : 0 < (f::bs).length := by simp
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.code.tag, rd, pos, show rv.plus (v 12) 0 = v 12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.header i (by omega) (by omega)) input.data ?_
    rw [show rv.plus p (len-(f::bs).length) = p+(len-(f::bs).length)
          from Nat.mod_eq_of_lt (by omega),
        show rv.plus (p+(len-(f::bs).length)) 0 = p+(len-(f::bs).length)
          from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.program i (by omega) (by omega)) input.head ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  have select : Extensions.Packing.sliceTag ((f::bs).headD 0) = true ↔
      t 13 = t 14 ∧ maskRegs rv t 12 ≠ maskRegs rv t 13 := tag_iff f
  unfold frame
  split at next
  · rename_i long
    rw [if_neg (fun yes => long (select.mp yes).1)]
    exact r.borrow h next regs link input dst short rd nonnull size
  rename_i low
  have mask := r.code.mask rv t
  dsimp only at mask
  have last := (regs.write 12 (rv.mask (t 12) 176) (by decide)).write 13 (rv.plus 0 128) (by decide)
  split at mask
  · rename_i special
    rw [if_neg (fun yes => (select.mp yes).2 special)]
    exact r.borrow h (next.then_tail r.leaf.toImage (by decide) mask) last link input dst short rd nonnull size
  rename_i compact
  rw [if_pos (select.mpr ⟨Decidable.byContradiction low, compact⟩)]
  exact r.borrowCompact h (next.then_tail r.leaf.toImage (by decide) mask) last link input dst rd nonnull

private theorem Reader.inspectSize (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+45) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+518))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24)
    (short : w 9 = 48) (rd : w 10 = v 12) (nonnull : p ≠ 0) :
    OperandStep text domain s v pc p len m (frame bs) := by
  let t := inspect rv w len (len-bs.length)
  have regs : Nested layout domain v pc u m t a := by
    unfold t inspect
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact n
  have next : Link.AtPC text domain s (fuel+4)
      (if len-bs.length ≥ len then site+88 else site+49) t a := by
    have := input.room
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.code.remaining, rd, show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.header i (by omega) (by omega)) input.size ?_
    refine Link.Reaches.load (fun i lo hi => h.header i (by omega) (by omega)) input.pos ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  cases bs with
  | nil =>
    rw [if_pos (by simp)] at next
    exact r.borrow h next regs link input dst short rd nonnull rfl
  | cons f bs =>
    have := input.remaining
    rw [if_neg (by simp only [List.length_cons] at *; omega)] at next
    exact r.peek h next regs link input dst short rd rfl rfl nonnull

theorem Reader.read (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel site u a)
    (frame : Frame domain v pc u a) (link : u 1 = address (start+518))
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rd : u 10 = v 12) (form : u 11 = 48) (dst : u 12 = base v+24) (nonnull : p ≠ 0) :
    OperandStep text domain s v pc p len m (Slice.frame bs) := by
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
  have out : rv.plus (u 12) 0 = base v+24 := by
    rw [dst]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  have op : rv.plus (u 11) 0 = 48 := by rw [form]; rfl
  have mode := r.code.mode rv (select rv w)
  dsimp only at mode
  have same : select rv w 9 = rv.plus 0 48 := op
  rw [if_neg (fun ne => ne same)] at mode
  exact r.inspectSize h (step.then_tail r.leaf.toImage (by decide) mode)
    ((regs rv).write 11 _ (by decide)) link data out op rd nonnull

theorem Reader.run (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+513) w a)
    (frame : Frame domain v pc w a) (input : OperandReader (v 12) p len a bs)
    (same : Outside v a m) (rd : w 12 = v 12) (nonnull : p ≠ 0) :
    OperandStep text domain s v pc p len m (Slice.frame bs) := by
  have setup := r.code.args rv w
  rw [Replay.direct_call r.code.call] at setup
  have call := hit.then_tail r.leaf.toImage (by decide) setup
  have live : Frame domain v pc (put (args rv w) 1 (address (start+518))) a := by
    unfold args
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact frame
  refine r.read h call live rfl input same ?_ rfl ?_ nonnull
  · change rv.plus (w 12) 0 = v 12
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  change rv.plus (w 2) 24 = base v+24
  rw [frame.sp]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)

theorem physical (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (family : b.toNat / 16 = 3) :
    ReleaseRange.physical Extensions.reader dir current depth b bs = Slice.frame bs := by
  obtain ⟨_, c, d, e, branch⟩ := no_control (b := b) (by rw [family]; decide)
  have empty : Extensions.opcode b [] = none :=
    (show ∀ j : Fin 256, let h := UInt8.ofFin j
      h.toNat / 16 = 3 → Extensions.opcode h [] = none by decide +kernel) b.toFin family
  have op : Extensions.opcode b bs = none := by
    simpa [Extensions.opcode, family] using empty
  rw [ReleaseRange.physical, Extensions.reader, op]
  simp only [Extensions.Packing.scan_slice family, Slice.frame]
  split
  · cases Wire.fixed 2 bs <;> rfl
  cases ok : ReleaseSliceFields.frame .short [] bs <;>
    simp [ReleaseControl.frame, family, c, d, e, branch, ok] <;> rfl

end Slice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
