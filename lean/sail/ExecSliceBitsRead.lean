import ExecSliceBitsAlu
import ExecSliceOutputField

/-! One iteration reads the byte under the bit cursor. When fewer
  than n bits remain in that byte, the span bound also justifies
  the second load. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 1200000

open VM

namespace BitsCode

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc slice fuel ptr width pad start bits n : Nat} {data : Bytes}

private theorem atIndex (cur : Cursor domain v w pc m ptr width pad start bits)
    (small : start < 2^31) (room : ptr + start/8 < 2^64) :
    atByte rv w 16 = ptr+start/8 := by
  have addr (op : Alu) : atByte op w 16 = op.plus (w 10) (op.shift (w 23) 3) := rfl
  rw [addr, cur.src, cur.pos, rightExact small (by decide),
    show start >>> 3 = start/8 from Nat.shiftRight_eq_div_pow _ _]
  exact Nat.mod_eq_of_lt room

private theorem available (cur : Cursor domain v w pc m ptr width pad start bits) (x : Nat) :
    loaded rv w x 17 = 8-start%8 := by
  have eq (op : Alu) : loaded op w x 17 = op.minus (w 12) (op.mask (w 23) 7) := rfl
  rw [eq, cur.eight, cur.pos, show rv.mask start 7 = start%8 from
    Nat.and_two_pow_sub_one_eq_mod start 3]
  simp only [rv, sub]
  omega

private theorem firstByte (code : BitsCode (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+212) w m)
    (cur : Cursor domain v w pc m ptr width pad start bits) (size : w 14 = n)
    (borrow : SourceOp.Borrow domain m ptr data)
    (small : data.length ≤ 520) {a : UInt8} (first : data[start/8]? = some a) :
    ∃ t, Cursor domain v t pc m ptr width pad start bits ∧ t 14 = n ∧ t 15 = a.toNat ∧
      t 16 = ptr + start/8 ∧ t 17 = 8 - start%8 ∧ Link.AtPC text domain s (fuel+6)
      (if 8-start%8 < n then slice+195 else slice+218) t m := by
  have := (List.getElem?_eq_some_iff.mp first).choose
  have := borrow.room
  have idx := atIndex cur (by omega) (by omega)
  have avail := available cur a.toNat
  have fields (op : Alu) : loaded op w a.toNat 14 = n ∧ loaded op w a.toNat 15 = a.toNat ∧
      loaded op w a.toNat 16 = atByte op w 16 := ⟨size, rfl, rfl⟩
  have ready : Cursor domain v (loaded rv w a.toNat) pc m ptr width pad start bits :=
    ((((cur.put 16 _ (by decide)).put 16 _ (by decide)).put 15 _ (by decide)).put 17 _
      (by decide)).put 17 _ (by decide)
  refine ⟨_, ready, (fields rv).1, (fields rv).2.1, (fields rv).2.2.trans idx, avail, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.read, idx, show rv.plus (ptr+start/8) 0 = ptr+start/8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => borrow.mapped k (by omega) (by omega))
    (borrow.bytes _ _ first) ?_
  dsimp only
  rw [avail, (fields rv).1]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem extract (code : BitsCode (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+212) w m)
    (cur : Cursor domain v w pc m ptr width pad start bits) (size : w 14 = n)
    (borrow : SourceOp.Borrow domain m ptr data) (small : data.length ≤ 520)
    (positive : 0 < n) (bound : n ≤ 8) (fits : start+n ≤ 8*data.length) :
    ∃ k t, Cursor domain v t pc m ptr width pad start bits ∧ t 14 = n ∧
      t 15 &&& ((1 <<< n)-1) = (field (unsigned data) (8*data.length) start n).toUInt8.toNat ∧
      Link.AtPC text domain s k (slice+201) t m := by
  have valid : start/8 < data.length := by omega
  let a := data[start/8]
  have first : data[start/8]? = some a := List.getElem?_eq_getElem valid
  obtain ⟨t, live, len, val, ptrEq, avail, next⟩ :=
    code.firstByte image hit cur size borrow small first
  by_cases cross : 8-start%8 < n
  · rw [if_pos cross] at next
    have second : start/8+1 < data.length := by omega
    let b := data[start/8+1]
    have more : data[start/8+1]? = some b := List.getElem?_eq_getElem second
    have ready : Cursor domain v (spanning rv t b.toNat) pc m ptr width pad start bits :=
      (((((live.put 16 _ (by decide)).put 17 _ (by decide)).put 15 _ (by decide)).put 17 _
        (by decide)).put 16 _ (by decide)).put 15 _ (by decide)
    refine ⟨fuel+6+6, _, ready, len, ?_, ?_⟩
    · rw [spanningExact live.eight len val avail bound cross, fieldTwo positive bound first more cross]
    have := borrow.room
    apply next.then_segment image (by decide)
    rw [code.two, ptrEq, show rv.plus (ptr+start/8) 1 = ptr+start/8+1 from Nat.mod_eq_of_lt (by omega),
      Nat.add_assoc]
    exact Link.Reaches.load (fun k lo hi => borrow.mapped k (by omega) (by omega))
      (borrow.bytes _ _ more) (Link.Reaches.tail _ _ _ _)
  rw [if_neg cross] at next
  have inside := Nat.le_of_not_gt cross
  have ready : Cursor domain v (single rv t) pc m ptr width pad start bits :=
    (live.put 16 _ (by decide)).put 15 _ (by decide)
  refine ⟨_, _, ready, len, ?_, next.then_tail image (by decide) (code.one rv t)⟩
  rw [singleExact len val avail inside, fieldOne positive bound first inside]

end BitsCode

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
