import ExecSliceBitsRead
import ExecSliceBitsStore

/-! Run the linked scalar bit loop for any valid source range.
  Induct on unfilled output bytes. Both the leading zeros and
  every byte already produced are disjoint from the next write. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open VM

namespace BitsCode

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc slice fuel ptr width pad start bits n : Nat} {data : Bytes}

private theorem loop (code : BitsCode (loadLinked text 0) slice) (image : Link.Image text)
    {count : Nat} {out : Bytes}
    (hit : Link.AtPC text domain s fuel (if count = 0 then slice+221 else slice+209) w m)
    (cur : Cursor domain v w pc m ptr width pad start bits)
    (borrow : SourceOp.Borrow domain m ptr data)
    (apart : ptr+data.length ≤ base v ∨ v 2 ≤ ptr)
    (fits : start+bits ≤ 8*data.length) (dataBound : data.length ≤ 520)
    (bitsBound : bits ≤ 255) (widthBound : width ≤ 255)
    (bytes : count = units bits) (space : pad+count = width)
    (previous : SourceOp.Borrow domain m (base v) out) (len : out.length = pad) :
    ∃ k t a, Active domain v t pc a ∧ t 19 = width ∧
      (∀ i, i < base v ∨ base v+width ≤ i → a i = m i) ∧
      SourceOp.Borrow domain a (base v) (out ++ emit data start bits count) ∧
      Link.AtPC text domain s k (slice+221) t a := by
  induction count generalizing fuel w m pad start bits out with
  | zero =>
    rw [emit, List.append_nil]
    exact ⟨_, w, m, cur.toActive, cur.size, fun _ _ => rfl, previous, hit⟩
  | succ k ih =>
    rw [if_neg (by omega)] at hit
    let size := chunk bits
    have pieces : bits = size+8*k ∧ 0 < size ∧ size ≤ 8 := by
      unfold units at bytes
      unfold size chunk
      split <;> omega
    obtain ⟨_, _, onField, takeBits, atField⟩ := code.select image hit cur
    obtain ⟨_, _, live, sizeReg, value, atStore⟩ :=
      code.extract image atField onField takeBits borrow dataBound pieces.2.1 pieces.2.2 (by omega)
    let b := (field (unsigned data) (8*data.length) start size).toUInt8
    let a := storeLE m 1 (base v+pad) b.toNat
    obtain ⟨_, ready, next⟩ := code.write image atStore live sizeReg value pieces.2.2
      (by omega) bitsBound (by omega) (by omega) widthBound
    simp only [show pad+1 = width ↔ k = 0 from by omega] at next
    have bound := cur.stack.top
    have input : SourceOp.Borrow domain a ptr data :=
      borrow.keep (fun i lo hi => store_outside _ _ _ _ _ (by omega))
    have more := appendByte cur.stack previous len (by omega) b
    obtain ⟨n, t, z, active, widthReg, kept, written, done⟩ :=
      ih next ready input (by omega) (by omega) (by unfold units; omega)
        (by omega) more (by simp [len])
    refine ⟨n, t, z, active, widthReg, fun i away =>
      (kept i away).trans (store_outside _ _ _ _ _ (by omega)), ?_, done⟩
    rw [List.append_assoc] at written
    exact written

theorem run (code : BitsCode (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+187) w m)
    (active : Active domain v w pc m) (widthReg : w 19 = width) (padReg : w 20 = pad)
    (startReg : w 23 = start) (bitsReg : w 24 = bits)
    (pointer : readLE m 8 (base v+256) = ptr) (borrow : SourceOp.Borrow domain m ptr data)
    (apart : data.length ≠ 0 → ptr+data.length ≤ base v ∨ v 2 ≤ ptr) (fits : start+bits ≤ 8*data.length)
    (dataBound : data.length ≤ 520) (bitsBound : bits ≤ 255) (widthBound : width ≤ 255)
    (padding : pad = width - units bits) (room : units bits ≤ width)
    (zeros : SourceOp.Borrow domain m (base v) (List.replicate pad 0)) :
    ∃ k t a, Active domain v t pc a ∧ t 19 = width ∧
      (∀ i, i < base v ∨ base v+width ≤ i → a i = m i) ∧
      SourceOp.Borrow domain a (base v) (List.replicate pad 0 ++ emit data start bits (units bits)) ∧
      Link.AtPC text domain s k (slice+221) t a := by
  have test := code.empty w
  rw [widthReg, padReg] at test
  by_cases empty : units bits = 0
  · rw [if_pos (by omega)] at test
    rw [empty, emit, List.append_nil]
    exact ⟨_, w, m, active, widthReg, fun _ _ => rfl, zeros, hit.then_tail image (by decide) test⟩
  rw [if_neg (by omega)] at test
  obtain ⟨_, cur, beginHit⟩ := code.beginLoop image (hit.then_tail image (by decide) test)
    active widthReg padReg startReg bitsReg pointer widthBound (by omega)
  have used : data.length ≠ 0 := by unfold units at empty; omega
  exact code.loop (fuel := fuel+1+7) image (by rw [if_neg empty]; exact beginHit) cur borrow
    (apart used) fits dataBound bitsBound widthBound rfl (by omega) zeros (by simp)

end BitsCode

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
