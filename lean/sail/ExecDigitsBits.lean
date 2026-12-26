import ExecDigitsBitsRead
import ExecDigitsBitsStore

/-! Run every linked iteration of DIGITS, with disjoint writes to
  the output array. The source offset of digit i is off+i*width
  even when the field crosses two bytes. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open VM

namespace DigitsBits

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel ptr width count off i : Nat} {data : Bytes}

private theorem loop (code : DigitsBits (loadLinked text 0) start) (image : Link.Image text)
    {n : Nat} (remaining : i+n = count)
    (hit : Link.AtPC text domain s fuel (if i = count then start+489 else start+320) w m)
    (cur : Cursor domain v w pc m ptr (off + i*width) width count i)
    (borrow : SourceOp.Borrow domain m ptr data)
    (apart : ptr+data.length ≤ base v ∨ v 2 ≤ ptr)
    (small : data.length ≤ 520) (fits : off+width*count ≤ 8*data.length)
    (positive : 1 ≤ width) (bound : width ≤ 8) (limit : count ≤ 64) :
    ∃ k t a, ByteCaller domain v t pc a ∧ t 13 = count ∧
      (∀ j, j < base v+536 + i ∨ base v+536+count ≤ j → a j = m j) ∧
      (∀ j, i ≤ j → j < count → readLE a 1 (base v+536 + j) =
        (field (unsigned data) (8*data.length) (off+j*width) width).toUInt8.toNat) ∧
      Link.AtPC text domain s k (start+489) t a := by
  induction n generalizing fuel i w m with
  | zero =>
    rw [if_pos (by omega)] at hit
    exact ⟨_, w, m, cur.toByteCaller, cur.length, fun _ _ => rfl, by intros; omega, hit⟩
  | succ n ih =>
    rw [if_neg (by omega)] at hit
    have step : i+1 ≤ count := by omega
    have part := Nat.mul_le_mul_right width step
    rw [Nat.succ_mul, Nat.mul_comm count width] at part
    have range : off + i*width + width ≤ 8*data.length := by omega
    obtain ⟨_, _, live, value, next⟩ :=
      code.extract image hit cur borrow small positive bound range
    let b := (field (unsigned data) (8*data.length) (off + i*width) width).toUInt8
    let z := storeLE m 1 (base v+536 + i) b.toNat
    obtain ⟨u, ready, more⟩ := code.write image next live value (by omega) step limit
    have cursor : Cursor domain v u pc z ptr (off+(i+1)*width) width count (i+1) := by
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact ready
    have := cur.stack.top
    have input : SourceOp.Borrow domain z ptr data :=
      borrow.keep (fun j lo hi => store_outside _ _ _ _ _ (by omega))
    obtain ⟨_, t, a, held, size, same, digits, reached⟩ :=
      ih (by omega) more cursor input
    refine ⟨_, t, a, held, size, fun j away =>
      (same j (by omega)).trans (store_outside _ _ _ _ _ (by omega)), ?_, reached⟩
    intro j lo hi
    by_cases first : j = i
    · subst j
      exact (read_same _ _ (fun k lower upper => same k (by omega))).trans
        (read_store _ _ _ _ b.toNat_lt)
    exact digits j (by omega) hi

theorem run (code : DigitsBits (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+320) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (offReg : w 10 = off) (cursorReg : w 5 = off) (widthReg : w 11 = width)
    (src : w 12 = ptr) (countReg : w 13 = count) (dst : w 14 = base v+536)
    (stop : w 15 = base v+536+count) (mask : w 16 = 2^width-1) (eight : w 17 = 8)
    (borrow : SourceOp.Borrow domain m ptr data) (apart : ptr+data.length ≤ base v ∨ v 2 ≤ ptr)
    (small : data.length ≤ 520) (fits : off+width*count ≤ 8*data.length)
    (positive : 1 ≤ width) (bound : width ≤ 8) (nonempty : 1 ≤ count) (limit : count ≤ 64) :
    ∃ n u z, ByteCaller domain v u pc z ∧ u 13 = count ∧
      (∀ i, i < base v+536 ∨ base v+536+count ≤ i → z i = m i) ∧
      SourceOp.Borrow domain z (base v+536) ((List.range count).map fun i =>
        (field (unsigned data) (8*data.length) (off + i*width) width).toUInt8) ∧
      Link.AtPC text domain s n (start+489) u z := by
  have cur : Cursor domain v w pc m ptr (off + 0*width) width count 0 := by
    rw [Nat.zero_mul, Nat.add_zero]
    exact ⟨active, offReg, cursorReg, widthReg, src, countReg, dst, stop, mask, eight⟩
  obtain ⟨_, u, z, held, size, same, digits, reached⟩ :=
    code.loop (fuel := fuel) image (Nat.zero_add count) (by rw [if_neg (by omega)]; exact hit)
      cur borrow apart small fits positive bound limit
  have := active.stack.fits 2
  have := active.stack.top
  refine ⟨_, u, z, held, size, same, ⟨?_, ?_, ?_⟩, reached⟩
  · rw [List.length_map, List.length_range]
    omega
  · intro j lo hi
    rw [List.length_map, List.length_range] at hi
    exact mapped j (by omega) (by omega)
  intro j b item
  have valid := (List.getElem?_eq_some_iff.mp item).choose
  rw [List.length_map, List.length_range] at valid
  rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_range]; exact valid),
    List.getElem_range, Option.map_some] at item
  rw [← Option.some.inj item]
  exact digits j (by omega) valid

end DigitsBits

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
