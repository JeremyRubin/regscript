import ExecDigitsBitsCode
import ExecSliceBitsAlu
import ExecSliceOutputField

/-! The field operations differ from packed slices only in register
  allocation. Reuse their word arithmetic for both the single-byte
  and crossing cases. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open VM

namespace DigitsBits

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel ptr width count off i : Nat} {data : Bytes}

private def asSlice (w : Registers) : Registers
  | 12 => w 17
  | 14 => w 11
  | 15 => w 6
  | 17 => w 28
  | _ => 0

private theorem atIndex (cur : Cursor domain v w pc m ptr off width count i)
    (small : off < 2^31) (room : ptr + off/8 < 2^64) :
    atByte rv w 7 = ptr+off/8 := by
  have addr (op : Alu) : atByte op w 7 = op.plus (w 12) (op.shift (w 5) 3) := rfl
  rw [addr, cur.src, cur.cursor, SliceOp.BitsCode.rightExact small (by decide),
    show off >>> 3 = off/8 from Nat.shiftRight_eq_div_pow _ _]
  exact Nat.mod_eq_of_lt room

private theorem available (cur : Cursor domain v w pc m ptr off width count i) (x : Nat) :
    loaded rv w x 28 = 8-off%8 := by
  have eq (op : Alu) : loaded op w x 28 = op.minus (w 17) (op.mask (w 10) 7) := rfl
  rw [eq, cur.eight, cur.pos, show rv.mask off 7 = off%8 from
    Nat.and_two_pow_sub_one_eq_mod off 3]
  simp only [rv, sub]
  omega

private theorem firstByte (code : DigitsBits (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+320) w m)
    (cur : Cursor domain v w pc m ptr off width count i)
    (borrow : SourceOp.Borrow domain m ptr data)
    (small : data.length ≤ 520) {a : UInt8} (first : data[off/8]? = some a) :
    ∃ t, Cursor domain v t pc m ptr off width count i ∧ t 6 = a.toNat ∧
      t 7 = ptr + off/8 ∧ t 28 = 8 - off%8 ∧ Link.AtPC text domain s (fuel+6)
      (if 8-off%8 < width then start+308 else start+326) t m := by
  have := (List.getElem?_eq_some_iff.mp first).choose
  have := borrow.room
  have idx := atIndex cur (by omega) (by omega)
  have avail := available cur a.toNat
  have fields (op : Alu) : loaded op w a.toNat 6 = a.toNat ∧
      loaded op w a.toNat 7 = atByte op w 7 := ⟨rfl, rfl⟩
  have ready : Cursor domain v (loaded rv w a.toNat) pc m ptr off width count i :=
    ((((cur.put 7 _ (by decide)).put 7 _ (by decide)).put 6 _ (by decide)).put 28 _
      (by decide)).put 28 _ (by decide)
  refine ⟨_, ready, (fields rv).1, (fields rv).2.trans idx, avail, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.read, idx, show rv.plus (ptr+off/8) 0 = ptr+off/8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => borrow.mapped k (by omega) (by omega))
    (borrow.bytes _ _ first) ?_
  dsimp only
  rw [avail, cur.size]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem extract (code : DigitsBits (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+320) w m)
    (cur : Cursor domain v w pc m ptr off width count i)
    (borrow : SourceOp.Borrow domain m ptr data) (small : data.length ≤ 520)
    (positive : 1 ≤ width) (bound : width ≤ 8) (fits : off+width ≤ 8*data.length) :
    ∃ k t, Cursor domain v t pc m ptr off width count i ∧
      rv.mask (t 6) (t 16) = (field (unsigned data) (8*data.length) off width).toUInt8.toNat ∧
      Link.AtPC text domain s k (start+314) t m := by
  have valid : off/8 < data.length := by omega
  let a := data[off/8]
  have first : data[off/8]? = some a := List.getElem?_eq_getElem valid
  obtain ⟨t, live, val, ptrEq, avail, next⟩ := code.firstByte image hit cur borrow small first
  have mask (x : Nat) : rv.mask x (t 16) = x &&& ((1 <<< width)-1) := by
    rw [live.mask, Nat.shiftLeft_eq, Nat.one_mul]
    rfl
  by_cases cross : 8-off%8 < width
  · rw [if_pos cross] at next
    have second : off/8+1 < data.length := by omega
    let b := data[off/8+1]
    have more : data[off/8+1]? = some b := List.getElem?_eq_getElem second
    have ready : Cursor domain v (spanning rv t b.toNat) pc m ptr off width count i :=
      (((((live.put 7 _ (by decide)).put 28 _ (by decide)).put 6 _ (by decide)).put 28 _
        (by decide)).put 7 _ (by decide)).put 6 _ (by decide)
    refine ⟨fuel+6+6, _, ready, ?_, ?_⟩
    · have eq (op : Alu) : spanning op t b.toNat 6 =
          SliceOp.BitsCode.spanning op (asSlice t) b.toNat 15 := rfl
      rw [eq, show spanning rv t b.toNat 16 = t 16 from rfl, mask,
        SliceOp.BitsCode.spanningExact (w := asSlice t) (a := a) (start := off)
          (n := width) live.eight live.size val avail bound cross b,
        SliceOp.fieldTwo positive bound first more cross]
    have := borrow.room
    apply next.then_segment image (by decide)
    rw [code.two, ptrEq, show rv.plus (ptr+off/8) 1 = ptr+off/8+1 from Nat.mod_eq_of_lt (by omega),
      Nat.add_assoc]
    exact Link.Reaches.load (fun k lo hi => borrow.mapped k (by omega) (by omega))
      (borrow.bytes _ _ more) (Link.Reaches.tail _ _ _ _)
  rw [if_neg cross] at next
  have inside := Nat.le_of_not_gt cross
  have ready : Cursor domain v (single rv t) pc m ptr off width count i :=
    (live.put 7 _ (by decide)).put 6 _ (by decide)
  refine ⟨_, _, ready, ?_, next.then_tail image (by decide) (code.one rv t)⟩
  have eq (op : Alu) : single op t 6 = SliceOp.BitsCode.single op (asSlice t) 15 := rfl
  rw [eq, show single rv t 16 = t 16 from rfl, mask,
    SliceOp.BitsCode.singleExact (w := asSlice t) (a := a) (start := off)
      (n := width) live.size val avail inside, SliceOp.fieldOne positive bound first inside]

end DigitsBits

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
