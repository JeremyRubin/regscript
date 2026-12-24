import WalkIfStore

/-! The first arm is checked before spilling registers. Only a split
  within the 32-bit active limit may be narrowed and used for the
  second subtraction. Scan mode always enters the first arm. -/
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
    (hit : Link.AtPC text domain s fuel (start+583) w a)
    (live : Frame domain v pc w a) (stack : Stack domain v) (fits : len < 2^32)
    (rd : w 11 = v 12) (size : w 14 = yes) (input : OperandReader (v 12) p len a bs) :
    let t := bounds rv w len (len-bs.length)
    Frame domain v pc t a ∧ Link.AtPC text domain s (fuel+4)
      (if yes ≤ bs.length then start+589 else start+587) t a := by
  let t := bounds rv w len (len-bs.length)
  have frame : Frame domain v pc t a := by
    unfold t bounds
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact live
  have first : Link.AtPC text domain s (fuel+4)
      (if yes ≤ bs.length then start+589 else start+587) t a := by
    have := input.room
    have := input.remaining
    apply hit.then_segment r.exit_.image (by decide)
    rw [r.enter.len, rd,
      show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (stack.field (by decide)) input.size ?_
    refine Link.Reaches.load (stack.field (by decide)) input.pos ?_
    dsimp only
    have val (op : Alu) : bounds op w len (len-bs.length) 6 = op.minus len (len-bs.length) := rfl
    rw [val, remaining fits (by omega), Nat.sub_sub_self input.remaining, size]
    split <;> exact Link.Reaches.tail _ _ _ _
  exact ⟨frame, first⟩

theorem Reader.checkSecond (r : Reader text start byte compact)
    (hit : Link.AtPC text domain s fuel (start+597) w a)
    (live : Nested layout domain v pc u m w a) (fits : len < 2^32)
    (limit : w 17 = len) (fromPC : w 5 = len-bs.length) (size : w 14 = yes)
    (other : w 15 = no) (valid : yes ≤ bs.length)
    (input : OperandReader (v 12) p len a bs) :
    let t := splitAt rv w
    Nested layout domain v pc u m t a ∧ t 14 = len-bs.length+yes ∧ t 8 = len-bs.length+yes ∧
      Link.AtPC text domain s (fuel+5)
        (if no ≤ bs.length-yes then start+604 else start+602) t a := by
  have := input.remaining
  let t := splitAt rv w
  have now : Nested layout domain v pc u m t a := by
    unfold t splitAt
    iterate 4 refine Nested.write ?_ _ _ (by decide)
    exact live
  have middle : t 14 = len-bs.length+yes := by
    change rv.plus (w 5) (w 14) = _
    rw [fromPC, size]; exact Nat.mod_eq_of_lt (by omega)
  have splitPC : t 8 = len-bs.length+yes := by
    have val (op : Alu) : splitAt op w 8 = op.right (op.left (splitAt op w 14) 32) 32 := rfl
    unfold t at middle ⊢
    rw [val, middle, truncate (by omega)]
  have before : t 5 = bs.length-yes := by
    have val (op : Alu) : splitAt op w 5 = op.minus (w 17) (splitAt op w 8) := rfl
    unfold t at splitPC ⊢
    rw [val, limit, splitPC, remaining fits (by omega)]
    omega
  have test := r.enter.splitAt rv w
  dsimp only at test
  have enough : t 5 ≥ w 15 ↔ no ≤ bs.length-yes := by rw [before,other]
  refine ⟨now, middle, splitPC, ?_⟩
  split
  · rename_i ok
    rw [if_pos (enough.mpr ok)] at test
    exact hit.then_tail r.exit_.image (by decide) test
  rename_i over
  rw [if_neg (mt enough.mp over)] at test
  exact hit.then_tail r.exit_.image (by decide) test

theorem Reader.secondBound (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+597) w a)
    (live : Nested layout domain v pc u m w a) (back : u 1 = address (start+264))
    (stack : Stack domain v) (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : fs.length < 36) (fits : len < 2^32) (fields : ScanStack v a fs)
    (saved : u 8 = v 12) (slot : w 12 = v 12+12*fs.length+24) (rd : w 11 = v 12)
    (limit : w 17 = len) (fromPC : w 5 = len-bs.length) (size : w 14 = yes)
    (other : w 15 = no) (scan : w 16 ≠ 0) (valid : yes ≤ bs.length)
    (input : OperandReader (v 12) p len a bs) :
    ScanReply text domain s v pc a (arms len fs yes no bs) := by
  have := input.remaining
  let t := splitAt rv w
  obtain ⟨now, middle, splitPC, next⟩ :=
    r.checkSecond hit live fits limit fromPC size other valid input
  rw [arms, if_pos valid]
  by_cases fitsNo : no ≤ bs.length-yes
  · rw [if_pos fitsNo]
    rw [if_pos fitsNo] at next
    have mode := r.enter.scan rv t
    rw [if_neg (show t 16 ≠ 0 from scan)] at mode
    have step := next.then_tail r.exit_.image (by decide) mode
    have resume : rv.plus (t 14) (t 15) = len-bs.length+yes+no := by
      rw [show t 14 = len-bs.length+yes from middle, show t 15 = no from other]
      exact Nat.mod_eq_of_lt (by omega)
    have middleReg (j : Registers) (x : Nat) : put j 9 x 8 = j 8 := rfl
    exact r.accept (pos := len-bs.length) (yes := yes) (no := no) h step
      (now.write 9 _ (by decide)) back stack apart small fits fields saved slot rd limit
      resume ((middleReg t _).trans splitPC) (by omega) input.pos
  rw [if_neg fitsNo]
  rw [if_neg fitsNo] at next
  have done := next.then_tail r.exit_.image (by decide) (r.enter.fail rv t)
  obtain ⟨_, j, _, frame, zero, ret⟩ :=
    (now.write 10 _ (by decide)).finish h r.exit_.image r.enter.pop done back
  change j 10 = 0 at zero
  have out := r.entry.test j
  rw [if_pos zero] at out
  exact r.reject (ret.then_tail r.exit_.image (by decide) out) frame zero

theorem Reader.enterScan (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+583) w a)
    (live : Frame domain v pc w a) (back : w 1 = address (start+264))
    (stack : Stack domain v) (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : fs.length < 36) (fits : len < 2^32) (fields : ScanStack v a fs)
    (saved : w 8 = v 12) (slot : w 12 = v 12+12*fs.length+24) (rd : w 11 = v 12)
    (size : w 14 = yes) (other : w 15 = no) (scan : w 16 ≠ 0)
    (input : OperandReader (v 12) p len a bs) :
    ScanReply text domain s v pc a (arms len fs yes no bs) := by
  let t := bounds rv w len (len-bs.length)
  obtain ⟨frame, first⟩ := r.checkFirst hit live stack fits rd size input
  by_cases ok : yes ≤ bs.length
  · rw [if_pos ok] at first
    obtain ⟨active, data, next⟩ := layout.push r.enter.push r.exit_.image first frame h
      (m := a) (fun _ _ _ => rfl) input
    have after := scanStack fields (by omega) apart active.same
    apply ScanReply.before active.same.scanChanges
    exact r.secondBound h next active back stack apart small fits after saved slot rd rfl rfl
      size other scan ok data
  rw [if_neg ok] at first
  rw [arms, if_neg ok]
  have reject := r.enter.reject t
  have link : t 1 = address (start+264) := back
  rw [link, target_aligned r.entry.room (by unfold address origin; omega), dispatch_zero] at reject
  have ret := first.then_tail r.exit_.image (by decide) reject
  have out := r.entry.test (put t 10 0)
  rw [if_pos (show put t 10 0 10 = 0 from rfl)] at out
  exact r.reject (ret.then_tail r.exit_.image (by decide) out) (frame.write 10 _ (by decide)) rfl

end Conditional

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
