import WalkUnaryScanCode
import WalkReduction
import WalkExtendedByte

/-! Preflight consumes the optional extended selector regardless of
whether it is a canonical source. Execution enforces that restriction. -/
namespace RegScript.RV64.SailProof.WalkBatch.Unary

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers}
  {pc p len start byte take fuel : Nat} {m a : RAM} {b kind : UInt8} {bs : List UInt8}

theorem ScanCode.source (code : ScanCode (loadLinked text 0) start byte)
    (leaf : Link.Leaf text byte rsByteBytes) (exit_ : ScanExit text start)
    (hit : Link.AtPC text domain s fuel (start+460) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rd : w 12 = v 12) (mode : w 8 = 1) :
    OperandStep text domain s v pc p len m (Wire.fixed 1 bs) := by
  have setup := code.prepare rv w
  rw [Replay.direct_call code.call] at setup
  have call := hit.then_tail leaf.toImage (by decide) setup
  let t := put (sourceArgs rv w) 1 (address (start+466))
  have live : Frame domain v pc t a := by
    unfold t sourceArgs
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have reader : rv.plus (w 12) 0 = v 12 := by
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have := h.top
  have := h.room
  have := h.fits 2
  have dst : rv.plus (w 2) 8 = base v+8 := by
    rw [frame.sp]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u,abi,held,status,back,rest⟩ :=
    live.byte leaf call (next := start+466) rfl reader dst (by decide) h input
  have test := code.valid u
  have away := same.local (bs := bs) h (dst := 8) (by decide)
  cases bs with
  | nil =>
    have zero : u 10 = 0 := status
    rw [if_pos zero] at test
    have bad := exit_.packed (back.then_tail leaf.toImage (by decide) test) held
    rw [zero] at bad
    exact ⟨_,away,bad⟩
  | cons src bs =>
    have ok : u 10 = 1 := status
    rw [if_neg (by omega)] at test
    have check := back.then_tail leaf.toImage (by decide) test
    have scan : u 8 = 1 := (abi 8 rfl).trans mode
    let result := sourceResult rv u src.toNat
    have next : Link.AtPC text domain s (fuel+6+12+1+6) (start+154) result
        (localByte v len 8 (src::bs) a) := by
      apply check.then_segment leaf.toImage (by decide)
      rw [code.check,held.sp,
        show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) localByte.value ?_
      dsimp only
      rw [if_pos (by omega)]
      exact Link.Reaches.tail _ _ _ _
    have saved : Frame domain v pc result (localByte v len 8 (src::bs) a) := by
      unfold result sourceResult
      iterate 5 refine Frame.write ?_ _ _ (by decide)
      exact held
    have one : result 10 = 1 := by
      change rv.join (u 8) (rv.xor (rv.ltU (rv.mask src.toNat 255) 15) 1) = 1
      rw [scan]
      change (1 ||| (sltu (rv.mask src.toNat 255) 15 ^^^ 1)) = 1
      unfold sltu
      split <;> rfl
    have done := exit_.packed next saved
    rw [one] at done
    exact ⟨_,away,done,rest⟩

theorem ScanCode.flagsScan (code : ScanCode (loadLinked text 0) start byte)
    (tail : TailTake text start take) (peek : Peek text domain s v pc start b kind p len bs m)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m (kind::bs))
    (scan : v 11 = 1) (flags : kind.toNat ≤ 47) :
    OperandStep text domain s v pc p len m (Wire.fixed 1 (kind::bs)) := by
  obtain ⟨_,w,frame,f,_,hit⟩ := peek
  rw [if_neg (by omega)] at hit
  have test := code.flags w
  rw [if_neg (by rw [f.mode,scan]; decide)] at test
  have one := (hit.then_tail tail.leaf.toImage (by decide) test).then_tail
    tail.leaf.toImage (by decide) (code.single rv w)
  have call := one.then_tail tail.leaf.toImage (by decide) (code.skip rv _)
  have reader : rv.plus (w 12) 0 = v 12 := by
    rw [f.rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  exact tail.run call ((frame.write 11 _ (by decide)).write 10 _ (by decide))
    h input (fun _ _ _ => rfl) reader rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Unary
