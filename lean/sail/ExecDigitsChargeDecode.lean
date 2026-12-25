import ExecDigitsChargeCode

/-! Decode a count of one to 64 digits, each one to eight bits wide.
  Only the two single-byte locals change before the bounds checks. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace DigitsCharge

open ReleaseDigitFields CSource.Charge
open WalkBatch (receipt bodyCost receipt_outside)

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {start pc fuel byte ptr len : Nat} {hi lo off : UInt8} {work : Work}

private theorem packedValues (hi lo : UInt8) :
    let f := ReleaseDigitFields.decode hi lo
    rv.plus (rv.join (rv.right lo.toNat 3) (rv.right (rv.left hi.toNat 63) 58)) 1 = f.count ∧
      rv.plus (rv.mask lo.toNat 7) 1 = f.width.toNat := by
  have := lo.toNat_lt
  have top : rv.right (rv.left hi.toNat 63) 58 = (hi.toNat%2) <<< 5 := by
    change ((hi.toNat <<< 63) % 2^64) >>> 58 = _
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  have low : rv.right lo.toNat 3 = lo.toNat/8 := Nat.shiftRight_eq_div_pow _ _
  have tiny : lo.toNat / 8 < 2^5 := by omega
  have field : rv.join (rv.right lo.toNat 3) (rv.right (rv.left hi.toNat 63) 58) =
      hi.toNat%2*32 + lo.toNat/8 := by
    rw [top, low]
    exact (Nat.or_comm _ _).trans (by rw [← Nat.shiftLeft_add_eq_or_of_lt tiny, Nat.shiftLeft_eq])
  have byte : (lo.toNat%8+1).toUInt8.toNat = lo.toNat%8+1 :=
    UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
  dsimp only
  rw [bytewise, field, show rv.mask lo.toNat 7 = lo.toNat%8 from Nat.and_two_pow_sub_one_eq_mod _ 3]
  dsimp only
  rw [byte]
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩

private theorem packedRegs (op : Alu) (w : Registers) (hi lo : Nat) :
    packed op w hi lo 13 = op.plus (op.join (op.right lo 3) (op.right (op.left hi 63) 58)) 1 ∧
      packed op w hi lo 11 = op.plus (op.mask lo 7) 1 := ⟨rfl, rfl⟩

def scratch (v : Registers) (m : RAM) (f : Fields) :=
  storeLE (storeLE m 1 (base v+1567) f.count) 1 (base v+1583) f.width.toNat

theorem scratch.keep {f : Fields} {i : Nat} (lo : i ≠ base v+1567) (hi : i ≠ base v+1583) :
    scratch v m f i = m i := by
  unfold scratch
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem unpack (code : DigitsCharge (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+242) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (high : readLE m 1 (base v+536) = hi.toNat)
    (low : readLE m 1 (base v+1566) = lo.toNat) :
    let f := ReleaseDigitFields.decode hi lo
    ∃ t, ByteCaller domain v t pc (scratch v m f) ∧ t 11 = f.width.toNat ∧ t 13 = f.count ∧
      Link.AtPC text domain s (fuel+12) (start+375) t (scratch v m f) := by
  let f := ReleaseDigitFields.decode hi lo
  have := active.stack.top
  have := active.stack.fits 2
  have room (i : Nat) (n : i < 1584) : rv.plus (base v) i = base v + i :=
    Nat.mod_eq_of_lt (by omega)
  have regs := packedRegs rv w hi.toNat lo.toNat
  have out := packedValues hi lo
  have count := regs.1.trans out.1
  have width := regs.2.trans out.2
  let t := packed rv w hi.toNat lo.toNat
  have live : Frame domain v t pc m := by
    unfold t packed
    iterate 9 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  refine ⟨t, ⟨live.keep (.refl _) (fun _ lo _ => scratch.keep (by omega) (by omega)),
    active.machine, active.dest, active.reader⟩, width, count, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.fields, active.sp, room 536 (by decide), room 1566 (by decide),
    room 1567 (by decide), room 1583 (by decide)]
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) high ?_
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) low ?_
  dsimp only
  rw [count, width]
  have cap : f.count ≤ 64 := (bounds hi lo).2.2.1
  exact Link.Reaches.store (Nat.mod_eq_of_lt (by omega : f.count < 256))
    (Link.Reaches.store (Nat.mod_eq_of_lt f.width.toNat_lt) (Link.Reaches.tail _ _ _ _))

end DigitsCharge

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
