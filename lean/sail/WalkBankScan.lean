import WalkBankBody

/-! Check the packed bank destination before entering the helper.
  Destination 15 fails without any bank ID, age or directory load. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Bank

variable {domain : Nat → Prop} {v u w t : Registers} {pc p len start site byte take word cursor fuel : Nat}
  {m a z : RAM} {s : Cpu} {text : List Nat} {bs banks wire : List UInt8} {b k age : UInt8}
  {d id dst selector arg : Nat}
  {slot offset next resultPC : Nat} {tail : Option Bytes}

private theorem Reader.read (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel site u a)
    (live : Frame domain v pc u a) (link : u 1 = address (start+572))
    (fields : Bindings domain v m d banks) (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rd : u 11 = v 12) (machine : u 10 = v 10) (kind : u 12 = k.toNat)
    (valid : b.toNat % 16 ≠ 15) :
    Step text domain s v pc p len m wire (parse banks b k bs) := by
  obtain ⟨n, data, next⟩ := layout.push r.code.push r.exit_.image hit live h same input
  exact r.initialScan h next n link fields data rd machine kind valid

theorem Reader.run (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (atBank : PackedPolicy.At text domain s v pc start b k a 565)
    (fields : Bindings domain v m d banks) (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (scan : v 11 ≠ 0) :
    Step text domain s v pc p len m (k::bs) (parse banks b k bs) := by
  obtain ⟨_, w, live, arg, hit⟩ := atBank
  change PackedPolicy.Live domain v pc b k w a at live
  have checkDst := r.entry.dst rv w
  dsimp only at checkDst
  have eq : w 13 = rv.plus 0 15 ↔ b.toNat % 16 = 15 := by
    rw [live.dst]
    exact (show ∀ i : Fin 256, lo (UInt8.ofFin i) = rv.plus 0 15 ↔ i.val % 16 = 15
      by decide +kernel) b.toFin
  let t := put w 12 (rv.plus 0 15)
  have frame : Frame domain v pc t a := live.toFrame.write 12 _ (by decide)
  by_cases bad : b.toNat % 16 = 15
  · rw [if_pos (eq.mpr bad)] at checkDst
    have next := hit.then_tail r.exit_.image (by decide) checkDst
    have last := next.then_tail r.exit_.image (by decide) (r.entry.reject rv t)
    unfold parse
    rw [if_pos bad]
    exact ⟨_, same, r.exit_.packed last (frame.write 10 _ (by decide))⟩
  rw [if_neg (mt eq.mp bad)] at checkDst
  have next := hit.then_tail r.exit_.image (by decide) checkDst
  have test := r.entry.mode rv t
  dsimp only at test
  rw [if_neg (show t 8 ≠ 0 by change w 8 ≠ 0; rw [live.flag]; exact scan)] at test
  have args := next.then_tail r.exit_.image (by decide) test
  have call := args.then_tail r.exit_.image (by decide) (Replay.direct_call r.entry.call _)
  have ready : Frame domain v pc (put (arguments rv t) 1 (address (start+572))) a := by
    unfold arguments
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact frame
  refine r.read h call ready rfl fields input same ?_ arg ?_ bad
  · change rv.plus (w 9) 0 = v 12
    rw [live.rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  change rv.plus (w 14) 0 = k.toNat
  rw [live.kind]; exact Nat.mod_eq_of_lt (by have := k.toNat_lt; omega)

end Bank

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
