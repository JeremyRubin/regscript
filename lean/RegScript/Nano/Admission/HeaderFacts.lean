import RegScript.Nano.Program.CompiledMerkle
import RegScript.Compute
import RegScript.Nano.Directory

namespace RegScript.NanoBase.HeaderFacts
open Std.Tactic.BVDecide ShaMessage CompiledMerkle

private def inv (p : Bit) : Bit := .un .not p
private theorem inv_eq (a : BVExpr.Assignment) (p : Bit) : flag a (inv p) = !(flag a p) := by
  simp [inv, flag]

def select (p : Bit) (x y : BVExpr w) : BVExpr w :=
  let mask : BVExpr w := .replicate w p (by simp)
  .bin (.bin x .and mask) .or (.bin y .and (.un .not mask))

private theorem rep_eq (a : BVExpr.Assignment) (p : Bit) (n m : Nat) (h : m = 1*n) :
    (BVExpr.replicate n p h).eval a = ((p.eval a).replicate n).cast h.symm := by
  subst m; rfl

theorem select_eq (a : BVExpr.Assignment) (p : Bit) (x y : BVExpr w) :
    (select p x y).eval a = if flag a p then x.eval a else y.eval a := by
  have mask : (BVExpr.replicate w p (by simp) : BVExpr w).eval a =
      ((p.eval a).replicate w).cast (by simp) := rep_eq ..
  simp only [select, BVExpr.eval_bin, BVExpr.eval_un, mask, BVBinOp.eval_and,
    BVBinOp.eval_or, BVUnOp.eval_not]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  split <;> rename_i h <;> simp only [flag] at h <;>
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_cast,
      BitVec.getLsbD_replicate, Nat.one_mul, hi, decide_true, Bool.true_and, Nat.mod_one] <;> simp_all

private def zero (x : BVExpr w) : Bit :=
  (List.finRange w).foldr (fun i r => band (inv (.extract i.val 1 x)) r) (.const 1)

private theorem zero_eq (a : BVExpr.Assignment) (x : BVExpr w) :
    flag a (zero x) = decide ((x.eval a).toNat = 0) := by
  have chk (is : List (Fin w)) :
      flag a (is.foldr (fun i r => band (inv (.extract i.val 1 x)) r) (.const 1)) =
        decide (∀ i ∈ is, (x.eval a).getLsbD i.val = false) := by
    induction is with
    | nil => simp [flag]
    | cons i is ih =>
      simp only [List.foldr_cons, band_eq, inv_eq, ih, List.forall_mem_cons]
      change _ = decide ((x.eval a).getLsbD i.val = false ∧ _)
      simp [flag]
  rw [zero, chk]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.mem_finRange, forall_const]
  rw [show (x.eval a).toNat = 0 ↔ x.eval a = 0 from @BitVec.toNat_inj w (x.eval a) 0]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa using h ⟨i,hi⟩
  · rintro h i; simp [h]

private def more (x : ByteExpr) : Bit := .extract 7 1 x
private def low (x : ByteExpr) : BVExpr 7 := .extract 0 7 x

private theorem byte_parts (a : BVExpr.Assignment) (x : ByteExpr) :
    flag a (more x) = decide (128 ≤ (byte a x).toNat) ∧
      ((low x).eval a).toNat = (byte a x).toNat % 128 := by
  have h : ∀ b : Fin 256,
      ((b.val.toUInt8.toBitVec.extractLsb' 7 1).getLsbD 0 = decide (128 ≤ b.val)) ∧
      (b.val.toUInt8.toBitVec.extractLsb' 0 7).toNat = b.val % 128 := by decide +kernel
  simpa [more, low, flag, byte] using h (byte a x).toFin

private structure Number (w : Nat) where
  ok : Bit
  val : BVExpr w

private def uleb : (k : Nat) → List ByteExpr → Number (7*k)
  | 0, _ | _+1, [] => ⟨.const 0,.const 0⟩
  | k+1, x::xs =>
    let next := uleb k xs
    let ext :=  more x
    let top := select ext next.val (.const 0)
    ⟨select ext (band next.ok (inv (zero next.val))) (.const (BitVec.ofBool (!xs.isEmpty))),
      .append top (low x) (by simp [Nat.mul_succ])⟩

private def decoded (a : BVExpr.Assignment) (r : Number w) : Option Nat :=
  if flag a r.ok then some ((r.val.eval a).toNat) else none

private def withRest (x : Option (Nat × List Compute.Byte)) :=
  x.bind fun (v,rest) => if rest.isEmpty then none else some v

private theorem flag_select (a : BVExpr.Assignment) (p x y : Bit) :
    flag a (select p x y) = if flag a p then flag a x else flag a y := by
  unfold flag
  rw [select_eq]
  cases h : (flag a p) <;> simp_all [flag]

private theorem uleb_step (k : Nat) (x : ByteExpr) (xs : List ByteExpr) (a : BVExpr.Assignment) :
    decoded a (uleb (k+1) (x::xs)) =
      if (byte a x).toNat < 128 then (if xs.isEmpty then none else some (byte a x).toNat)
      else (decoded a (uleb k xs)).bind fun n =>
        if n = 0 then none else some ((byte a x).toNat-128 + 128*n) := by
  have parts := byte_parts a x
  have yes (b : Bool) : flag a (.const (BitVec.ofBool b)) = b := by cases b <;> simp [flag]
  simp only [uleb, decoded, flag_select, yes, band_eq, inv_eq, zero_eq, select_eq, BVExpr.eval_const,
    BVExpr.eval_append, BitVec.toNat_append, parts.1, parts.2, decide_eq_true_eq]
  by_cases short : (byte a x).toNat < 128
  · simp [short, Nat.not_le_of_gt short, Nat.mod_eq_of_lt short]
  · have bound := (byte a x).toNat_lt
    have loweq : (byte a x).toNat %128 = (byte a x).toNat -128 := by omega
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega : (byte a x).toNat%128 < 2^7)]
    cases flag a (uleb k xs).ok <;> by_cases z : ((uleb k xs).val.eval a).toNat = 0 <;>
      simp [short, Nat.le_of_not_lt short, z, loweq, Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]

private theorem eval_uleb (k : Nat) (xs : List ByteExpr) (a : BVExpr.Assignment) :
    decoded a (uleb k xs) = withRest (Compute.readUleb k (xs.map fun x => (byte a x).toFin)) := by
  induction k generalizing xs with
  | zero => simp [uleb, decoded, withRest, flag, Compute.readUleb]
  | succ k ih =>
    cases xs with
    | nil => simp [uleb, decoded, withRest, flag, Compute.readUleb]
    | cons x xs =>
      rw [uleb_step, ih]
      simp only [List.map_cons, Compute.readUleb, UInt8.toFin_val]
      split
      · simp [withRest]
      · cases Compute.readUleb k (xs.map fun x => (byte a x).toFin) with
        | none => rfl
        | some pair =>
          obtain ⟨n,rest⟩ := pair
          cases n <;> cases rest <;> rfl

private def banksOK (x : BVExpr 7) : Bit :=
  inv (.extract 7 1 (.bin (.append (.const 0#1) x rfl : BVExpr 8) .add (.const 63)))

private def amountOK (x : BVExpr 28) : Bit :=
  inv (.extract 28 1 (.bin (.append (.const 0#1) x rfl : BVExpr 29) .add (.const 264435455)))

private theorem banks_eq (a : BVExpr.Assignment) (x : BVExpr 7) :
    flag a (banksOK x) = decide ((x.eval a).toNat ≤ 64) := by
  rw [banksOK, inv_eq]
  change _ = (x.eval a).ule 64
  simp only [flag, BVExpr.eval_extract, BVExpr.eval_bin, BVExpr.eval_append, BVExpr.eval_const, BVBinOp.eval_add]
  bv_decide

private theorem amount_eq (a : BVExpr.Assignment) (x : BVExpr 28) :
    flag a (amountOK x) = decide ((x.eval a).toNat ≤ Compute.blockLimit) := by
  rw [amountOK, inv_eq]
  change _ = (x.eval a).ule 4000000
  simp only [flag, BVExpr.eval_extract, BVExpr.eval_bin, BVExpr.eval_append, BVExpr.eval_const, BVBinOp.eval_add]
  bv_decide

structure Pins where
  accepted : Bit
  hasDeclared : Bit
  banks : BVExpr 7
  amount : BVExpr 28

def pins : List ByteExpr → Pins
  | [] => ⟨.const 0, .const 0, .const 0, .const 0⟩
  | x::xs =>
    let n := uleb 4 xs
    let marked := more x
    let ok := select marked (band n.ok (amountOK n.val)) (.const (BitVec.ofBool (!xs.isEmpty)))
    ⟨band (banksOK (low x)) ok, marked, low x, n.val⟩

private def readPins (a : BVExpr.Assignment) (f : Pins) : Option Compute.Header :=
  if flag a f.accepted then
    some ⟨(f.banks.eval a).toNat, if flag a f.hasDeclared then some (f.amount.eval a).toNat else none⟩
  else none

private theorem digits_ok (a : BVExpr.Assignment) (n : Number 28) (banks : Nat) :
    (if flag a (band n.ok (amountOK n.val)) then some (⟨banks,some (n.val.eval a).toNat⟩ : Compute.Header) else none) =
      (decoded a n).bind (fun k => if k ≤ Compute.blockLimit then some ⟨banks,some k⟩ else none) := by
  rw [band_eq, amount_eq, decoded]
  cases flag a n.ok <;> by_cases (n.val.eval a).toNat ≤ Compute.blockLimit <;> simp_all

theorem pins_eq (xs : List ByteExpr) (a : BVExpr.Assignment) :
    readPins a (pins xs) = (Compute.readHeader (xs.map fun x => (byte a x).toFin)).map Prod.fst := by
  cases xs with
  | nil => simp [pins, readPins, flag, Compute.readHeader]
  | cons x xs =>
    have bp := byte_parts a x
    have small := banks_eq a (low x)
    rw [bp.2] at small
    have valid (b : Bool) : flag a (.const (BitVec.ofBool b)) = b := by cases b <;> simp [flag]
    simp only [pins, readPins, List.map_cons, Compute.readHeader, UInt8.toFin_val, band_eq, flag_select,
      small, bp.1, bp.2, valid, decide_eq_true_eq]
    by_cases bank : (byte a x).toNat%128 ≤ 64
    · by_cases short : (byte a x).toNat < 128
      · simp [bank, Nat.not_lt_of_ge bank, short, Nat.not_le_of_gt short]
        cases xs <;> rfl
      · simp only [bank, decide_true, Bool.true_and, Nat.not_lt_of_ge bank, if_false, short,
          Nat.le_of_not_lt short, if_true, decide_true]
        rw [← band_eq, digits_ok, eval_uleb]
        generalize Compute.readUleb 4 (xs.map fun x => (byte a x).toFin) = digits
        cases digits with
        | none => rfl
        | some pair =>
          obtain ⟨n,rest⟩ := pair
          by_cases bound : n ≤ Compute.blockLimit <;> cases rest <;>
            simp [withRest, bound, Nat.not_lt_of_ge, Nat.lt_of_not_ge]
    · simp [bank, Nat.lt_of_not_ge bank]

theorem valid_eq (xs : List ByteExpr) (a : BVExpr.Assignment) :
    flag a (pins xs).accepted = (Compute.readHeader (xs.map fun x => (byte a x).toFin)).isSome := by
  have h := congrArg Option.isSome (pins_eq xs a)
  unfold readPins at h
  cases ha : flag a (pins xs).accepted <;> simpa [ha] using h

/-- Bit 36 marks a valid header, bit 35 a declared budget, bits 28..34
carry the bank count and the low 28 bits carry the canonical ULEB. -/
def expression (bs : List ByteExpr) : BVExpr 37 :=
  let f := pins bs
  .append f.accepted (.append f.hasDeclared (.append f.banks f.amount rfl) rfl) rfl

def decode (v : BitVec 37) : Option Compute.Header :=
  if v.getLsbD 36 then some ⟨(v.extractLsb' 28 7).toNat,
    if v.getLsbD 35 then some (v.extractLsb' 0 28).toNat else none⟩ else none

theorem expression_eq (xs : List ByteExpr) (a : BVExpr.Assignment) :
    decode ((expression xs).eval a) = (Compute.readHeader (xs.map fun x => (byte a x).toFin)).map Prod.fst := by
  rw [← pins_eq]
  simp only [decode, expression, readPins, BVExpr.eval_append, flag]
  have top (b c : BitVec 1) (k : BitVec 7) (n : BitVec 28) :
      (b ++ (c ++ (k ++ n))).getLsbD 36 = b.getLsbD 0 ∧
      (b ++ (c ++ (k ++ n))).getLsbD 35 = c.getLsbD 0 ∧
      (b ++ (c ++ (k ++ n))).extractLsb' 28 7 = k ∧
      (b ++ (c ++ (k ++ n))).extractLsb' 0 28 = n := by bv_decide
  obtain ⟨vb,vc,vk,vn⟩ := top ((pins xs).accepted.eval a) ((pins xs).hasDeclared.eval a)
    ((pins xs).banks.eval a) ((pins xs).amount.eval a)
  rw [vb,vc,vk,vn]
  rfl

def circuit (n : Nat) := Circuit.wordProgram (expression (symbolic n))

def evaluate (bs : Bytes) := decode ((circuit bs.length).compute (assignment bs.toArray.toVector))

theorem evaluate_eq (bs : Bytes) : evaluate bs = (Compute.readHeader (bs.map UInt8.toFin)).map Prod.fst := by
  rw [evaluate, circuit, Circuit.compute_eq, expression_eq]
  have h := bytes_eq bs.toArray.toVector
  change (symbolic bs.length).map (byte (assignment bs.toArray.toVector)) = bs at h
  have hw := congrArg (List.map UInt8.toFin) h
  simpa only [List.map_map, Function.comp_def] using congrArg (fun wire => (Compute.readHeader wire).map Prod.fst) hw

private def packed (bs : Bytes) := (Directory.readHeader (bs.map UInt8.toFin)).map Prod.fst
@[csimp] private theorem evaluate_packed : evaluate = packed := by
  funext bs; rw [evaluate_eq, packed, Directory.readHeader_eq]

end RegScript.NanoBase.HeaderFacts
