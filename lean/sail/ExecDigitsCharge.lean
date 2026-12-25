import ExecDigitsChargeCheck
import ExecDigitsChargeSetup

/-! A failed bounds check or fee check changes only the base frame.
  Success also posts the exact receipt and leaves the linked DIGITS
  loop ready to read its first input bit. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace DigitsCharge

open ReleaseDigitFields CSource.Charge
open WalkBatch (receipt bodyCost receipt_outside)

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {start pc fuel byte ptr len : Nat} {hi lo off : UInt8} {work : Work}

private theorem sameReceipt {a : RAM} {i : Nat} (same : a i = m i) :
    receipt v a work i = receipt v m work i := by
  simp only [receipt, storeLE, same]

theorem run (code : DigitsCharge (loadLinked text 0) start)
    (byteCode : ByteCode (loadLinked text 0) start byte) (layout : Layout (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+242) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (high : readLE m 1 (base v+536) = hi.toNat)
    (low : readLE m 1 (base v+1566) = lo.toNat)
    (offset : readLE m 1 (base v+1568) = off.toNat)
    (pointer : readLE m 8 (base v+16) = ptr) (size : readLE m 8 (base v+24) = len)
    (small : len ≤ 520) (data : PolicyOp.VerifyMachine domain v m work) :
    let f := ReleaseDigitFields.decode hi lo
    if off.toNat+f.width.toNat*f.count > 8*len ∨ work.remaining.toNat < f.count then
      ∃ a, (∀ i, i < base v ∨ v 2 ≤ i → a i = m i) ∧
        PolicyOp.Answer text domain s v pc a false
    else ∃ a n u, (∀ i, i < base v ∨ v 2 ≤ i → a i = receipt v m (bodyCost work f.count) i) ∧
      ByteCaller domain v u pc a ∧ u 10 = off.toNat ∧ u 5 = off.toNat ∧
      u 11 = f.width.toNat ∧ u 12 = ptr ∧ u 13 = f.count ∧ u 14 = base v+536 ∧
      u 15 = base v+536+f.count ∧ u 16 = 2^f.width.toNat-1 ∧ u 17 = 8 ∧
      Link.AtPC text domain s n (start+409) u a := by
  let f := ReleaseDigitFields.decode hi lo
  let a := scratch v m f
  have := active.stack.top
  have := data.above
  have same (i : Nat) (away : i < base v ∨ v 2 ≤ i) : a i = m i :=
    scratch.keep (by omega) (by omega)
  have lowSlots (i : Nat) (lo : i < base v+1567) : a i = m i :=
    scratch.keep (by omega) (by omega)
  have step : readLE a 1 (base v+1568) = off.toNat :=
    (read_same _ _ (fun i lo hi => scratch.keep (by omega) (by omega))).trans offset
  have lenSlot : readLE a 8 (base v+24) = len :=
    (read_same _ _ (fun i _ hi => lowSlots i (by omega))).trans size
  have ptrSlot : readLE a 8 (base v+16) = ptr :=
    (read_same _ _ (fun i _ hi => lowSlots i (by omega))).trans pointer
  have machine := data.keep (a := a) (fun i lo _ => same i (by omega))
  obtain ⟨_, _, cap, _, narrow⟩ := bounds hi lo
  obtain ⟨_, held, width, count, next⟩ := code.unpack image hit active mapped high low
  have test := code.check (f := f) byteCode layout image next held mapped width count cap
    step lenSlot small machine
  dsimp only
  split
  · rename_i bad
    rw [if_pos bad] at test
    exact ⟨a, same, test⟩
  rename_i valid
  rw [if_neg valid] at test
  obtain ⟨_, live, x, y, balance, z, paid⟩ := test
  obtain ⟨u, run⟩ := code.setup (f := f) image paid live mapped x y balance z cap narrow ptrSlot
    machine (Nat.le_of_not_gt (fun short => valid (.inr short)))
  exact ⟨_, _, u, fun i away => sameReceipt (same i away), run⟩

end DigitsCharge

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
