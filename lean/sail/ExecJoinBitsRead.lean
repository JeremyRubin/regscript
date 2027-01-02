import ExecJoinBitsReadLength
import ExecDigitsChargeCheck
import SourceReturn

/-! Save all three packed bytes and validate the seven-bit shift
  before either source lookup. Only the low bits address the sources. -/
namespace RegScript.RV64.SailProof.BaseOp.JoinRead

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel byte source : Nat} {l r shift : UInt8}

private theorem lowBits (x : UInt8) : rv.mask x.toNat 127 = (x%128).toNat :=
  (show ∀ i : Fin 256, let b := UInt8.ofFin i
    rv.mask b.toNat 127 = (b%128).toNat by decide +kernel) x.toFin

theorem decode (code : JoinRead (loadLinked text 0) start byte source)
    (byteCode : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+147) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (left : readLE m 1 (base v+1560) = l.toNat) (right : readLE m 1 (base v+1583) = r.toNat)
    (amount : readLE m 1 (base v+1559) = shift.toNat) :
    let a := storeLE m 1 (base v+1559) (shift%128).toNat
    if 64 < (shift%128).toNat then PolicyOp.Answer text domain s v pc a false
    else ∃ u n, Writer domain v u pc a ∧ JoinFields u l r shift ∧
      Link.AtPC text domain s n (start+154) u a := by
  have := active.stack.top
  have := active.stack.fits 2
  let a := storeLE m 1 (base v+1559) (shift%128).toNat
  let t := put (put (put (put (put w 18 shift.toNat) 19 l.toNat) 20 r.toNat)
    10 (shift%128).toNat) 11 64
  have held : Frame domain v t pc m := by
    unfold t
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  have live : Writer domain v t pc a :=
    ⟨held.keep (fun _ _ => rfl) (fun i lo _ => store_outside _ _ _ _ _ (by omega)),
      active.machine, active.dest⟩
  have step : Link.AtPC text domain s (fuel+7)
      (if 64 < (shift%128).toNat then start+738 else start+154) t a := by
    apply hit.then_segment image (by decide)
    rw [code.limit, active.sp,
      show rv.plus (base v) 1559 = base v+1559 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 1560 = base v+1560 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 1583 = base v+1583 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) amount ?_
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) left ?_
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) right ?_
    dsimp only
    rw [lowBits]
    refine Link.Reaches.store (show rv.byte (shift%128).toNat = (shift%128).toNat from
      Nat.mod_eq_of_lt (shift%128).toNat_lt) ?_
    change Link.Reaches domain (if 64 < (shift%128).toNat then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  dsimp only
  split
  · rename_i big
    rw [if_pos big] at step
    exact DigitsCharge.reject byteCode layout image step live.toFrame
  rename_i small
  rw [if_neg small] at step
  exact ⟨_, _, live, ⟨rfl, rfl, rfl⟩, step⟩

theorem invokeLeft (code : JoinRead (loadLinked text 0) start byte source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+154) w m)
    (active : Writer domain v w pc m) (room : v 10+352 ≤ 2^64) (fields : JoinFields w l r shift) :
    ∃ u n, Writer domain v u pc m ∧ JoinFields u l r shift ∧ u 10 = v 10 ∧ u 12 = base v+528 ∧
      SourceOp.Args u (start+159) (l%128) ∧ Link.AtPC text domain s n source u m := by
  have := active.stack.top
  have := active.stack.fits 2
  let t := put (put (put w 11 (l%128).toNat) 12 (base v+528)) 10 (v 10)
  have args := code.first rv w
  rw [active.sp, active.machine, fields.high, lowBits,
    show rv.plus (base v) 528 = base v+528 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (active.stack.fits _)] at args
  have call := (hit.then_tail image (by decide) args).then_tail image
    (by decide) (Replay.direct_call code.firstCall _)
  refine ⟨put t 1 (address (start+159)), _, ⟨?_, active.machine, active.dest⟩,
    ⟨fields.raw, fields.high, fields.low⟩, rfl, rfl, ⟨rfl, code.firstPC, rfl, room, ?_⟩, call⟩
  · unfold t
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  change base v+528+16 ≤ 2^64
  omega

theorem invokeRight (code : JoinRead (loadLinked text 0) start byte source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+159) w m)
    (active : Writer domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (room : v 10+352 ≤ 2^64) (fields : JoinFields w l r shift) (one : w 10 = 1)
    (right : readLE m 1 (base v+1583) = r.toNat) :
    ∃ u n, Writer domain v u pc m ∧ JoinFields u l r shift ∧ u 10 = v 10 ∧ u 12 = base v+8 ∧
      SourceOp.Args u (start+166) (r%128) ∧ Link.AtPC text domain s n source u m := by
  have := active.stack.top
  have := active.stack.fits 2
  have test := code.leftOK w
  rw [one, if_neg (by decide)] at test
  let t := put (put (put (put w 10 r.toNat) 11 (r%128).toNat) 12 (base v+8)) 10 (v 10)
  have args : Link.AtPC text domain s (fuel+1+4) (start+164) t m := by
    apply (hit.then_tail image (by decide) test).then_segment image (k := 4) (by decide)
    rw [code.second, active.sp, active.machine,
      show rv.plus (base v) 1583 = base v+1583 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (active.stack.fits _)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) right ?_
    dsimp only
    rw [lowBits]
    exact Link.Reaches.tail _ _ _ _
  have call := args.then_tail image (by decide) (Replay.direct_call code.secondCall _)
  refine ⟨put t 1 (address (start+166)), _, ⟨?_, active.machine, active.dest⟩,
    ⟨fields.raw, fields.high, fields.low⟩, rfl, rfl, ⟨rfl, code.secondPC, rfl, room, ?_⟩, call⟩
  · unfold t
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  change base v+8+16 ≤ 2^64
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.JoinRead
