import RegScript.Nano.Circuit.BitFacts
import RegScript.Nano.Control.Call

namespace RegScript.NanoBase.ReceiptProgram
open Std.Tactic.BVDecide

/-- Bits 0..31 carry entry cost, 32..63 initial fuel, 64..95 final
fuel modulo 2^32, and bit 96 indicates additional nonzero fuel bits.
Publish spent in the original entry-cost pins. -/
def calculate (input : BVExpr 128) : BVExpr 32 :=
  let x : BVExpr 33 := .append (.const (0#1)) (.extract 32 32 input) rfl
  let y : BVExpr 33 := .append (.const (0#1)) (.extract 64 32 input) rfl
  let diff := BVExpr.bin x .add (.bin (.un .not y) .add (.const 1))
  let under := BVExpr.bin (.extract 32 1 diff) .or (.extract 96 1 input)
  let mask : BVExpr 32 := .replicate 32 (.un .not under) rfl
  .bin (.extract 0 32 input) .add (.bin (.extract 0 32 diff) .and mask)

private def expr := calculate (.var 0)

private def p := Circuit.wordProgram expr
private abbrev size := 128+p.size
private def caller : Layout 128 size := .slice 0 (by unfold size; omega)
private def scratch : Layout p.size size := .slice 128 (by unfold size; omega)
private def out : Layout 32 size := .slice 0 (by unfold size; omega)
private def wire (atom : BVBit) : Source 128 :=
  if h : atom.idx.val < 128 then .pin ⟨atom.idx.val,h⟩ else .literal false

def body : Body size := p.call caller scratch out wire

def encode (spent budget finalFuel : UInt32) (overflow : Bool) : BitVec 128 :=
  (BitVec.ofNat 32 overflow.toNat) ++ (finalFuel.toBitVec ++ (budget.toBitVec ++ spent.toBitVec))

private def frame (bits : BitVec 128) : Frame size := fun i => bits.getLsbD i.val

private def result (f : Frame size) : UInt32 :=
  ⟨(BitVec.ofBoolListLE (List.ofFn fun i => out.get f i)).cast (by simp)⟩

theorem calculate_eq (v : BVExpr 128) (a : BVExpr.Assignment) (spent budget finalFuel : UInt32) (over : Bool)
    (input : v.eval a = encode spent budget finalFuel over) :
    (calculate v).eval a = (if over || budget < finalFuel then spent else spent+(budget-finalFuel)).toBitVec := by
  simp only [calculate,BVExpr.eval_bin,BVExpr.eval_extract,BVExpr.eval_append,BVExpr.eval_un,
    BVExpr.eval_const,BVExpr.eval_replicate,input,BVUnOp.eval,BVBinOp.eval,encode]
  simp (disch := decide) only [BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_append_eq_of_le]
  simp only [Nat.reduceAdd, Nat.reduceSub, BitVec.extractLsb'_eq_self]
  have low (x y : BitVec 32) :
      ((0#1 ++ x) + (~~~(0#1 ++ y) + 1)).extractLsb' 0 32 = x - y := by
    rw [← BitVec.setWidth_eq_extractLsb' (by decide), BitVec.setWidth_add _ _ (by decide),
      BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_not (by decide),
      BitVec.setWidth_append_eq_right, BitVec.setWidth_append_eq_right]
    exact congrArg (x + ·) (BitVec.neg_eq_not_add y).symm |>.trans (BitVec.add_neg_eq_sub ..)
  rw [BitFacts.mask, BitVec.not_or, BitVec.getLsbD_and]
  erw [BitFacts.noBorrow finalFuel.toBitVec budget.toBitVec, low]
  have bit : (~~~((BitVec.ofNat 32 over.toNat).extractLsb' 0 1)).getLsbD 0 = !over := by
    cases over <;> decide
  simp only [bit, UInt32.toNat_toBitVec, ← UInt32.le_iff_toNat_le, ← UInt32.not_lt, decide_not]
  rw [Bool.and_comm, ← Bool.not_or]
  cases over || decide (budget < finalFuel) <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true,
      BitVec.and_allOnes, UInt32.toBitVec_add, UInt32.toBitVec_sub]
  simp

private theorem packed (spent budget finalFuel : UInt32) (over : Bool) :
    expr.eval (.leaf ⟨encode spent budget finalFuel over⟩) =
      (if over || budget < finalFuel then spent else spent+(budget-finalFuel)).toBitVec := by
  exact calculate_eq _ _ _ _ _ _ rfl

private theorem run_eq (a b c : UInt32) (over : Bool) :
    (run body (frame (encode a b c over))).map result =
      some (if over || b < c then a else a+(b-c)) := by
  let bits := encode a b c over
  have apart (i : Fin 128) : scratch.localPin (caller.pin i) = none := by
    simp [scratch, caller, Layout.slice, Nat.not_le_of_gt i.isLt]
  have off (i : Fin p.size) : out.localPin (scratch.pin i) = none := by
    simp [scratch, out, Layout.slice, show ¬128+i.val < 32 by omega]
  have h (atom : BVBit) : (wire atom).read (caller.get (frame bits)) =
      BVExpr.Assignment.toAIGAssignment (.leaf ⟨bits⟩) atom := by
    change _ = bits.getLsbD atom.idx.val
    by_cases ok : atom.idx.val < 128
    · simp [wire, ok, Source.read, caller, Layout.slice, Layout.get, frame]
    · simp [wire, ok, Source.read, BitVec.getLsbD_of_ge _ _ (by omega : 128 ≤ atom.idx.val)]
  obtain ⟨f, done, val, _⟩ := Circuit.call_eq expr caller scratch out wire
    (frame bits) (.leaf ⟨bits⟩) apart off h
  change run body (frame bits) = some f at done
  change (run body (frame bits)).map result = _
  rw [done, Option.map_some]
  apply congrArg some
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((BitVec.ofBoolListLE (List.ofFn fun k => out.get f k)).cast (by simp)).getLsbD i = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some, val, bits, packed]

def spent (entry fuel : UInt32) (left : Nat) : UInt32 :=
  let bits := encode entry fuel left.toUInt32 (decide (2^32 ≤ left))
  ((runVector body (Vector.ofFn (frame bits))).map (fun v => result (readVector v))).getD 0

theorem amount_eq (entry fuel : UInt32) (left : Nat) :
    (if decide (2^32 ≤ left) || fuel < left.toUInt32 then entry else entry+(fuel-left.toUInt32)) =
      entry + (fuel.toNat-left).toUInt32 := by
  by_cases fits : left < 2^32
  · have same : left.toUInt32.toNat = left := UInt32.toNat_ofNat_of_lt' fits
    by_cases funded : left ≤ fuel.toNat
    · have hf : left.toUInt32 ≤ fuel := by simpa [UInt32.le_iff_toNat_le, same]
      simp only [show ¬2^32 ≤ left by omega, decide_false, Bool.false_or, decide_eq_true_eq, if_neg (UInt32.not_lt.mpr hf)]
      apply congrArg (entry + ·)
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ hf, same, UInt32.toNat_ofNat_of_lt']
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) fuel.toNat_lt
    · have hf : fuel < left.toUInt32 := by simpa [UInt32.lt_iff_toNat_lt, same] using Nat.lt_of_not_ge funded
      simp [Nat.not_le_of_gt fits, hf, Nat.sub_eq_zero_of_le (by omega : fuel.toNat ≤ left)]
  · have := fuel.toNat_lt
    simp [Nat.le_of_not_gt fits, Nat.sub_eq_zero_of_le (by omega : fuel.toNat ≤ left)]

theorem spent_eq (entry fuel : UInt32) (left : Nat) :
    spent entry fuel left = entry + (fuel.toNat-left).toUInt32 := by
  have h := run_eq entry fuel left.toUInt32 (decide (2^32 ≤ left))
  let f := frame (encode entry fuel left.toUInt32 (decide (2^32 ≤ left)))
  change (run body f).map result = _ at h
  rw [← show readVector (Vector.ofFn f) = f by funext i; simp [readVector], ← runVector_eq] at h
  have obs := congrArg (fun x => x.getD 0) h
  have use : spent entry fuel left = (if decide (2^32 ≤ left) || fuel < left.toUInt32
      then entry else entry+(fuel-left.toUInt32)) := by
    simpa only [spent, f, Option.map_map, Function.comp_def, Option.getD_some] using obs
  exact use.trans (amount_eq entry fuel left)

end RegScript.NanoBase.ReceiptProgram
