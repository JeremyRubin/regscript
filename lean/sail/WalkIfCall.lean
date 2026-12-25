import WalkIfEnter

/-! Reload the selector and both lengths and verify the slot address.
  The two shifts and subtraction scale the live frame count by twelve. -/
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

private theorem stride (small : n < 36) :
    rv.minus (rv.left n 4) (rv.left n 2) = 12*n :=
  (show ∀ i : Fin 36, rv.minus (rv.left i.val 4) (rv.left i.val 2) = 12 * i.val
    by decide +kernel) ⟨n,small⟩

private theorem addressOfSlot (stack : Stack domain v) (small : n < 36)
    (rd : w 8 = v 12) (x : Nat) :
    arguments rv w n x yes no 12 = v 12+12*n+24 := by
  have value (op : Alu) : arguments op w n x yes no 12 =
      op.plus (op.plus (w 8) (op.minus (op.left n 4) (op.left n 2))) 24 := rfl
  have := stack.room
  rw [value, rd, stride small,
    show rv.plus (v 12) (12*n) = v 12+12*n from Nat.mod_eq_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

private theorem argFacts (op : Alu) (w : Registers) (n x yes no next : Nat) :
    let t := put (arguments op w n x yes no) 1 next
    t 1 = next ∧ t 8 = w 8 ∧ t 11 = op.plus (w 8) 0 ∧
    t 12 = arguments op w n x yes no 12 ∧ t 14 = yes ∧ t 15 = no ∧
    t 16 = op.plus (w 9) 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem callFrame (op : Alu) (live : Frame domain v pc w a) (n x yes no next : Nat) :
    Frame domain v pc (put (arguments op w n x yes no) 1 next) a := by
  unfold arguments
  iterate 13 refine Frame.write ?_ _ _ (by decide)
  exact live

theorem Reader.startBranch (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+250) w a)
    (live : Frame domain v pc w a) (stack : Stack domain v) (small : n < 36)
    (count : readLE a 4 (v 12+460) = n) (rd : w 8 = v 12) (mode : w 9 = v 11)
    (firstSize : readLE a 8 (base v+24) = yes)
    (secondSize : readLE a 8 (base v+8) = no) :
    ∃ t, Frame domain v pc t a ∧ t 1 = address (start+264) ∧ t 8 = v 12 ∧
      t 11 = v 12 ∧ t 12 = v 12+12*n+24 ∧ t 14 = yes ∧ t 15 = no ∧ t 16 = v 11 ∧
      t 10 = rv.plus (w 18) 0 ∧ t 13 = readLE a 1 (base v+23) ∧
      Link.AtPC text domain s (fuel+14) (start+583) t a := by
  let x := readLE a 1 (base v+23)
  let t := put (arguments rv w n x yes no) 1 (address (start+264))
  have := h.fits 2
  have := h.room
  have := h.top
  have := stack.room
  have call : Link.AtPC text domain s (fuel+14) (start+583) t a := by
    apply hit.then_segment r.exit_.image (by decide)
    rw [r.entry.setup, rd, live.sp,
      show rv.plus (v 12) 460 = v 12+460 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 23 = base v+23 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (stack.field (by decide)) count ?_
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega))
      (show readLE a 1 (base v+23) = x from rfl) ?_
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) firstSize ?_
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) secondSize ?_
    rw [Replay.direct_call r.entry.call]
    exact Link.Reaches.tail _ _ _ _
  have ready := callFrame rv live n x yes no (address (start+264))
  obtain ⟨back, saved, reader, addr, firstVal, secondVal, modeVal⟩ :=
    argFacts rv w n x yes no (address (start+264))
  have rdArg : rv.plus (w 8) 0 = v 12 := by
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have slot := addr.trans (addressOfSlot (yes := yes) (no := no) stack small rd x)
  have flag : rv.plus (w 9) 0 = v 11 := by
    rw [mode]; exact Nat.mod_eq_of_lt (h.fits 11)
  exact ⟨t, ready, back, saved.trans rd, reader.trans rdArg, slot, firstVal, secondVal,
    modeVal.trans flag, rfl, rfl, call⟩

theorem Reader.call (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+250) w a)
    (live : Frame domain v pc w a) (stack : Stack domain v) (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : fs.length < 36) (fits : len < 2^32) (fields : ScanStack v a fs)
    (input : OperandReader (v 12) p len a bs) (rd : w 8 = v 12)
    (mode : w 9 = v 11) (scanning : v 11 ≠ 0)
    (firstSize : readLE a 8 (base v+24) = yes)
    (secondSize : readLE a 8 (base v+8) = no) :
    ScanReply text domain s v pc a (arms len fs yes no bs) := by
  obtain ⟨t, ready, back, saved, reader, slot, firstVal, secondVal, modeVal, _, _, call⟩ :=
    r.startBranch h hit live stack small fields.depth rd mode firstSize secondSize
  exact r.enterScan h call ready back stack apart small fits fields saved slot reader
    firstVal secondVal (mt (Eq.trans modeVal.symm) scanning) input

end Conditional

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
