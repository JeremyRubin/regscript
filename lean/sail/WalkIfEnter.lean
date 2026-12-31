import WalkIfStore

/-! Check both IF ranges before narrowing offsets and computing the slot. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Conditional

open Native.Scan

variable {domain : Nat → Prop} {v u w t : Registers} {pc p len start byte compact fuel : Nat}
  {m a z : RAM} {s : Cpu} {text : List Nat} {bs rest wire : List UInt8} {fs : List Saved}
  {n pos yes no d addr : Nat} {cond : UInt8} {bytes : List Nat}
  {mid stop : Nat}

private theorem remaining (fits : len < 2^32) (posOK : pos ≤ len) :
    rv.minus len pos = len-pos := by
  change (len + 2^64 - pos) % 2^64 = len-pos
  omega

private theorem truncate (small : pos < 2^32) :
    rv.right (rv.left pos 32) 32 = pos := by
  change ((pos <<< 32) % 2^64) >>> 32 = pos
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : pos*2^32 < 2^64)]
  omega

theorem Reader.checkFirst (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+211) w a)
    (live : Frame domain v pc w a) (stack : Stack domain v) (fits : len < 2^32)
    (rd : w 9 = v 12) (first : readLE a 8 (base v+24) = yes)
    (input : OperandReader (v 12) p len a bs) :
    let t := bounds rv w len (len-bs.length) yes
    Frame domain v pc t a ∧ Link.AtPC text domain s (fuel+5)
      (if bs.length < yes then start+63 else start+216) t a := by
  refine ⟨?_, ?_⟩
  · unfold bounds
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact live
  have := input.room
  have := input.remaining
  have := h.top
  have := h.fits 2
  apply hit.then_segment r.exit_.image (by decide)
  rw [r.entry.first, rd, live.sp,
    show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (stack.field (by decide)) input.size ?_
  refine Link.Reaches.load (stack.field (by decide)) input.pos ?_
  refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) first ?_
  dsimp only
  have val (op : Alu) : bounds op w len (len-bs.length) yes 12 = op.minus len (len-bs.length) := rfl
  rw [val, remaining fits (by omega), Nat.sub_sub_self input.remaining]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Reader.checkSecond (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+216) w a)
    (live : Frame domain v pc w a) (fits : len < 2^32)
    (size : w 11 = len) (cursor : w 13 = pos) (first : w 14 = yes) (room : pos+yes ≤ len)
    (second : readLE a 8 (base v+16) = no) :
    let t := splitAt rv w no
    Frame domain v pc t a ∧ t 19 = pos+yes ∧ t 13 = pos+yes ∧
      Link.AtPC text domain s (fuel+6)
        (if len-(pos+yes) < no then start+63 else start+222) t a := by
  have mid : rv.plus (w 13) (w 14) = pos+yes := by
    rw [cursor, first]; exact Nat.mod_eq_of_lt (by omega)
  have low (op : Alu) : splitAt op w no 19 =
      op.right (op.left (op.plus (w 13) (w 14)) 32) 32 := rfl
  have splitPC := low rv
  rw [mid, truncate (by omega)] at splitPC
  refine ⟨?_, splitPC, mid, ?_⟩
  · unfold splitAt
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact live
  have := h.top
  have := h.fits 2
  apply hit.then_segment r.exit_.image (by decide)
  rw [r.entry.second, live.sp,
    show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) second ?_
  dsimp only
  have val (op : Alu) : splitAt op w no 14 = op.minus (w 11) (splitAt op w no 19) := rfl
  rw [val, splitPC, size, remaining fits room]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem stride (small : n < 36) :
    rv.minus (rv.left n 4) (rv.left n 2) = 12*n :=
  (show ∀ i : Fin 36, rv.minus (rv.left i.val 4) (rv.left i.val 2) = 12 * i.val
    by decide +kernel) ⟨n,small⟩

theorem Reader.prepare (r : Reader text start byte compact)
    (hit : Link.AtPC text domain s fuel (start+222) w a)
    (live : Frame domain v pc w a) (stack : Stack domain v) (small : n < 36)
    (depth : readLE a 4 (v 12+460) = n) (rd : w 9 = v 12) (mode : w 8 = v 11)
    (middle : w 13 = mid) (other : w 12 = no) (room : mid+no < 2^32) :
    let t := slotRegs rv w n
    Frame domain v pc t a ∧ t 14 = v 12+12*n ∧ t 10 = v 12 ∧ t 12 = mid+no ∧
      Link.AtPC text domain s (fuel+8) (if v 11 = 0 then start+485 else start+230) t a := by
  have := stack.room
  have facts (op : Alu) :
      let t := slotRegs op w n
      Frame domain v pc t a ∧
      t 14 = op.plus (w 9) (op.minus (op.left n 4) (op.left n 2)) ∧
      t 10 = op.plus (w 9) 0 ∧ t 12 = op.plus (w 13) (w 12) := by
    refine ⟨?_, rfl, rfl, rfl⟩
    unfold slotRegs
    iterate 7 refine Frame.write ?_ _ _ (by decide)
    exact live
  obtain ⟨frame, slot, reader, resume⟩ := facts rv
  rw [rd, stride small] at slot
  rw [rd] at reader
  rw [middle, other] at resume
  refine ⟨frame, slot.trans (Nat.mod_eq_of_lt (by omega)),
    reader.trans (Nat.mod_eq_of_lt (by omega)), resume.trans (Nat.mod_eq_of_lt (by omega)), ?_⟩
  apply hit.then_segment r.exit_.image (by decide)
  rw [r.entry.prepare, rd, mode, show rv.plus (v 12) 460 = v 12+460 from
    Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (stack.field (by decide)) depth ?_
  dsimp only
  split <;> exact Link.Reaches.tail _ _ _ _

end Conditional

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
