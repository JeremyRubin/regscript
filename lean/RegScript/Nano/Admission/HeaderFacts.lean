import RegScript.Nano.Circuit.BitFacts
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
    ⟨select ext (band next.ok (inv (zero next.val))) (.const 1),
      .append top (low x) (by simp [Nat.mul_succ])⟩

private def decoded (a : BVExpr.Assignment) (r : Number w) : Option Nat :=
  if flag a r.ok then some ((r.val.eval a).toNat) else none

private def amountOnly (x : Option (Nat × List Compute.Byte)) :=
  x.map Prod.fst

private theorem flag_select (a : BVExpr.Assignment) (p x y : Bit) :
    flag a (select p x y) = if flag a p then flag a x else flag a y := by
  unfold flag
  rw [select_eq]
  cases h : (flag a p) <;> simp_all [flag]

private theorem uleb_step (k : Nat) (x : ByteExpr) (xs : List ByteExpr) (a : BVExpr.Assignment) :
    decoded a (uleb (k+1) (x::xs)) =
      if (byte a x).toNat < 128 then some (byte a x).toNat
      else (decoded a (uleb k xs)).bind fun n =>
        if n = 0 then none else some ((byte a x).toNat-128 + 128*n) := by
  have parts := byte_parts a x
  have yes : flag a (.const 1) = true := by simp [flag]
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
    decoded a (uleb k xs) = amountOnly (Compute.readUleb k (xs.map fun x => (byte a x).toFin)) := by
  induction k generalizing xs with
  | zero => simp [uleb, decoded, amountOnly, flag, Compute.readUleb]
  | succ k ih =>
    cases xs with
    | nil => simp [uleb, decoded, amountOnly, flag, Compute.readUleb]
    | cons x xs =>
      rw [uleb_step, ih]
      simp only [List.map_cons, Compute.readUleb, UInt8.toFin_val]
      split
      · simp [amountOnly]
      · cases Compute.readUleb k (xs.map fun x => (byte a x).toFin) with
        | none => rfl
        | some pair =>
          obtain ⟨n,rest⟩ := pair
          cases n <;> rfl

private def amountOK (x : BVExpr 28) : Bit :=
  inv (.extract 28 1 (.bin (.append (.const 0#1) x rfl : BVExpr 29) .add (.const 264435455)))

private theorem amount_eq (a : BVExpr.Assignment) (x : BVExpr 28) :
    flag a (amountOK x) = decide ((x.eval a).toNat ≤ Compute.blockLimit) := by
  rw [amountOK, inv_eq]
  change _ = (x.eval a).ule 4000000
  simp only [flag, BVExpr.eval_extract, BVExpr.eval_bin, BVExpr.eval_append, BVExpr.eval_const, BVBinOp.eval_add]
  have top := BitFacts.carry (x.eval a) 264435455#28
  rw [BitVec.getLsbD_extractLsb', show decide (0 < 1) = true by rfl, Bool.true_and]
  change (!(((0#1 ++ x.eval a) + (0#1 ++ 264435455#28)).getLsbD 28)) = _
  rw [top]
  simp [BitVec.ule, ← decide_not]
  omega

/-- Bit eight distinguishes an absent routine byte from a present zero. -/
private def peek : List ByteExpr → BVExpr 9
  | [] => .const 0
  | x::_ => .append (.const 1#1) x rfl

private def following : Nat → List ByteExpr → BVExpr 9
  | 0, _ | _+1, [] => .const 0
  | k+1, x::xs => select (more x) (following k xs) (peek xs)

private def nextByte : List Compute.Byte → BitVec 9
  | [] => 0
  | x::_ => 1#1 ++ (UInt8.ofFin x).toBitVec

private theorem peek_eq (xs : List ByteExpr) (a : BVExpr.Assignment) :
    (peek xs).eval a = nextByte (xs.map fun x => (byte a x).toFin) := by
  cases xs <;> rfl

private theorem following_eq (k : Nat) (xs : List ByteExpr) (a : BVExpr.Assignment)
    {n : Nat} {rest : List Compute.Byte}
    (ok : Compute.readUleb k (xs.map fun x => (byte a x).toFin) = some (n,rest)) :
    (following k xs).eval a = nextByte rest := by
  induction k generalizing xs n with
  | zero => contradiction
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [following, select_eq, (byte_parts a x).1]
      simp only [List.map_cons,Compute.readUleb,UInt8.toFin_val] at ok
      split at ok
      · rename_i short
        cases ok
        simpa [Nat.not_le_of_gt short] using peek_eq xs a
      · rename_i long
        simp only [Nat.le_of_not_lt long,decide_true,if_true]
        simp only [bind, Option.bind_eq_some_iff] at ok
        obtain ⟨⟨v,t⟩,read,last⟩ := ok
        split at last <;> cases last
        exact ih xs read

/-- The carry from adding 65 distinguishes codes 63 through 127. -/
def extended (code : BVExpr 7) : Bit :=
  .extract 7 1 (.bin (.append (.const 0#1) code rfl : BVExpr 8) .add (.const 65))

theorem extended_eq (a : BVExpr.Assignment) (code : BVExpr 7) :
    flag a (extended code) = decide (63 ≤ (code.eval a).toNat) := by
  change _ = (63#7).ule (code.eval a)
  simp only [extended, flag, BVExpr.eval_extract, BVExpr.eval_bin, BVExpr.eval_append,
    BVExpr.eval_const, BVBinOp.eval_add]
  have top := BitFacts.carry (code.eval a) 65#7
  rw [BitVec.getLsbD_extractLsb', show decide (0 < 1) = true by rfl, Bool.true_and]
  change (((0#1 ++ code.eval a) + (0#1 ++ 65#7)).getLsbD 7) = _
  rw [top]
  simp [BitVec.ule]

private def canonical (code : BVExpr 7) (n : ByteExpr) : Bit :=
  let large : Bit := .extract 7 1 (.bin (.append (.const 0#1) code rfl : BVExpr 8) .add (.const 57))
  let many := inv (zero (.extract 3 5 n))
  let both := band (same (.append (.const 0#1) code rfl) (literal 70)) (same n (literal 7))
  .bin (.bin large .or many) .or both

private theorem canonical_eq (a : BVExpr.Assignment) (code : BVExpr 7) (n : ByteExpr) :
    flag a (canonical code n) = decide (71 ≤ (code.eval a).toNat ∨ 8 ≤ (n.eval a).toNat ∨
      ((code.eval a).toNat = 70 ∧ (n.eval a).toNat = 7)) := by
  have bor (x y : Bit) : flag a (.bin x .or y) = (flag a x || flag a y) := by simp [flag]
  rw [canonical,bor,bor,inv_eq,zero_eq,band_eq,same_eq,same_eq]
  have large : flag a (.extract 7 1 (.bin (.append (.const 0#1) code rfl : BVExpr 8) .add (.const 57))) =
      decide (71 ≤ (code.eval a).toNat) := by
    change _ = (71#7).ule (code.eval a)
    simp only [flag, BVExpr.eval_extract, BVExpr.eval_bin, BVExpr.eval_append, BVExpr.eval_const, BVBinOp.eval_add]
    have top := BitFacts.carry (code.eval a) 57#7
    rw [BitVec.getLsbD_extractLsb', show decide (0 < 1) = true by rfl, Bool.true_and]
    change (((0#1 ++ code.eval a) + (0#1 ++ 57#7)).getLsbD 7) = _
    rw [top]
    simp [BitVec.ule]
  rw [large]
  apply Bool.eq_iff_iff.mpr
  simp [byte, literal, ← UInt8.toNat_inj, or_assoc, Nat.shiftRight_eq_div_pow]
  have app : (0#1 ++ code.eval a).toNat = (code.eval a).toNat := by
    rw [BitVec.toNat_append]; simp
  rw [app, show (70 : UInt8).toNat = 70 by rfl, show (7 : UInt8).toNat = 7 by rfl]
  have := (n.eval a).isLt
  omega

structure Pins where
  accepted : Bit
  hasDeclared : Bit
  code : BVExpr 7
  amount : BVExpr 28
  extra : ByteExpr

private def validCounts (code : BVExpr 7) (next : BVExpr 9) :=
  select (extended code) (band (.extract 8 1 next) (canonical code (.extract 0 8 next))) (.const 1)

def pins : List ByteExpr → Pins
  | [] => ⟨.const 0, .const 0, .const 0, .const 0, .const 0⟩
  | x::xs =>
    let n := uleb 4 xs
    let marked := more x
    let next := select marked (following 4 xs) (peek xs)
    let ok := select marked (band n.ok (amountOK n.val)) (.const 1)
    ⟨band ok (validCounts (low x) next), marked, low x, n.val, .extract 0 8 next⟩

def fields (code extra : Nat) (amount : Option Nat) : Compute.Header :=
  if code < 63 then ⟨code%8,code/8,amount⟩ else ⟨code-63,extra,amount⟩

private def readPins (a : BVExpr.Assignment) (f : Pins) : Option Compute.Header :=
  if flag a f.accepted then
    some (fields (f.code.eval a).toNat (f.extra.eval a).toNat
      (if flag a f.hasDeclared then some (f.amount.eval a).toNat else none))
  else none

private theorem counts_eq (a : BVExpr.Assignment) (code : BVExpr 7) (next : BVExpr 9)
    (rest : List Compute.Byte) (amount : Option Nat) (eq : next.eval a = nextByte rest) :
    (if flag a (validCounts code next) then
      some (fields (code.eval a).toNat ((BVExpr.extract 0 8 next).eval a).toNat amount)
    else none) = (Compute.readCounts (code.eval a).toNat amount rest).map Prod.fst := by
  rw [validCounts,flag_select,extended_eq,band_eq,canonical_eq]
  by_cases short : (code.eval a).toNat < 63
  · simp [short, Nat.not_le_of_gt short, fields, Compute.readCounts, flag]
  cases rest with
  | nil => simp [short,Nat.le_of_not_lt short,Compute.readCounts,flag,eq,nextByte]
  | cons b bs =>
    have present : flag a (.extract 8 1 next) = true := by
      rw [flag,BVExpr.eval_extract,eq,nextByte]
      exact (show ∀ x : BitVec 8, ((1#1 ++ x).extractLsb' 8 1).getLsbD 0 = true by bv_normalize) _
    have val : ((BVExpr.extract 0 8 next).eval a).toNat = b.val := by
      rw [BVExpr.eval_extract,eq,nextByte]
      change ((1#1 ++ (UInt8.ofFin b).toBitVec).extractLsb' 0 8).toNat = _
      rw [show ∀ x : BitVec 8, (1#1 ++ x).extractLsb' 0 8 = x by bv_normalize]
      rfl
    rw [present,val]
    simp [short,Nat.le_of_not_lt short, Compute.readCounts, fields,guard,failure,
      show (8 ≤ (code.eval a).toNat-63) ↔ 71 ≤ (code.eval a).toNat by omega,
      show ((code.eval a).toNat-63 = 7) ↔ (code.eval a).toNat = 70 by omega]
    split <;> rfl

theorem pins_eq (xs : List ByteExpr) (a : BVExpr.Assignment) :
    readPins a (pins xs) = (Compute.readHeader (xs.map fun x => (byte a x).toFin)).map Prod.fst := by
  cases xs with
  | nil => simp [pins,readPins,flag,Compute.readHeader]
  | cons x xs =>
    have bp := byte_parts a x
    have top := eval_uleb 4 xs a
    have yes : flag a (.const 1) = true := by simp [flag]
    simp only [pins, readPins, List.map_cons, Compute.readHeader, UInt8.toFin_val, band_eq, flag_select,
      bp.1, decide_eq_true_eq, ← bp.2]
    by_cases short : (byte a x).toNat < 128
    · have suffix : (select (more x) (following 4 xs) (peek xs)).eval a =
          nextByte (xs.map fun x => (byte a x).toFin) := by
        rw [select_eq,bp.1,if_neg (by simp [Nat.not_le_of_gt short]),peek_eq]
      simp only [Nat.not_le_of_gt short,if_false,yes,Bool.true_and,short,if_true]
      exact counts_eq a _ _ _ _ suffix
    simp only [Nat.le_of_not_lt short,if_true,short,if_false,amount_eq]
    cases read : Compute.readUleb 4 (xs.map fun x => (byte a x).toFin) with
    | none =>
      rw [read] at top
      simp [decoded,amountOnly] at top
      simp [top]
    | some pair =>
      obtain ⟨v,rest⟩ := pair
      rw [read] at top
      simp [decoded,amountOnly] at top
      have suffix : (select (more x) (following 4 xs) (peek xs)).eval a = nextByte rest := by
        rw [select_eq,bp.1,if_pos (by simp [Nat.le_of_not_lt short])]
        exact following_eq _ _ _ read
      simp only [top.1,top.2,Bool.true_and,bind,Option.bind_some]
      by_cases cap : v ≤ Compute.blockLimit
      · simp only [cap,decide_true,Bool.true_and,Nat.not_lt_of_ge cap,if_false]
        exact counts_eq a _ _ _ _ suffix
      · simp [cap,Nat.lt_of_not_ge cap]

theorem valid_eq (xs : List ByteExpr) (a : BVExpr.Assignment) :
    flag a (pins xs).accepted = (Compute.readHeader (xs.map fun x => (byte a x).toFin)).isSome := by
  have h := congrArg Option.isSome (pins_eq xs a)
  unfold readPins at h
  cases ha : flag a (pins xs).accepted <;> simpa [ha] using h

private def regionCount (code : BVExpr 7) : BVExpr 7 :=
  select (extended code) (.bin code .add (.const 65))
    (.append (.const 0#4) (.extract 0 3 code) rfl)

private def routineCount (code : BVExpr 7) (extra : ByteExpr) : ByteExpr :=
  select (extended code) extra (.append (.const 0#4) (.extract 3 4 code) rfl)

private theorem fields_eq (a : BVExpr.Assignment) (code : BVExpr 7) (extra : ByteExpr)
    (amount : Option Nat) :
    (⟨((regionCount code).eval a).toNat, ((routineCount code extra).eval a).toNat, amount⟩ : Compute.Header) =
      fields (code.eval a).toNat (extra.eval a).toNat amount := by
  have bound := (code.eval a).isLt
  simp only [regionCount,routineCount,select_eq,extended_eq,decide_eq_true_eq,fields]
  by_cases short : (code.eval a).toNat < 63
  · simp only [short,if_true,Nat.not_le_of_gt short,if_false,BVExpr.eval_append,BVExpr.eval_const,
      BVExpr.eval_extract,BitVec.toNat_append,BitVec.toNat_zero,Nat.zero_shiftLeft,Nat.zero_or,
      BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Compute.Header.mk.injEq]
    simp only [and_true]
    omega
  · simp only [short,if_false,Nat.le_of_not_lt short,if_true,BVExpr.eval_bin,BVBinOp.eval_add,
      BVExpr.eval_const,BitVec.toNat_add,Compute.Header.mk.injEq]
    change ((code.eval a).toNat + 65) % 128 = _ ∧ _ ∧ _
    exact ⟨by omega,trivial,trivial⟩

/-- Bits 37..44 hold the routine count and bits 28..34 hold the region count.
Bits 36 and 35 mark success and an explicit contribution respectively. -/
def expression (bs : List ByteExpr) : BVExpr 45 :=
  let f := pins bs
  .append (routineCount f.code f.extra) (.append f.accepted (.append f.hasDeclared
    (.append (regionCount f.code) f.amount rfl) rfl) rfl) rfl

def decode (v : BitVec 45) : Option Compute.Header :=
  if v.getLsbD 36 then some ⟨(v.extractLsb' 28 7).toNat, (v.extractLsb' 37 8).toNat,
    if v.getLsbD 35 then some (v.extractLsb' 0 28).toNat else none⟩ else none

theorem expression_eq (xs : List ByteExpr) (a : BVExpr.Assignment) :
    decode ((expression xs).eval a) = (Compute.readHeader (xs.map fun x => (byte a x).toFin)).map Prod.fst := by
  rw [← pins_eq]
  simp only [decode, expression, readPins, BVExpr.eval_append, flag]
  have top (r : BitVec 8) (b c : BitVec 1) (k : BitVec 7) (n : BitVec 28) :
      (r ++ (b ++ (c ++ (k ++ n)))).getLsbD 36 = b.getLsbD 0 ∧
      (r ++ (b ++ (c ++ (k ++ n)))).getLsbD 35 = c.getLsbD 0 ∧
      (r ++ (b ++ (c ++ (k ++ n)))).extractLsb' 28 7 = k ∧
      (r ++ (b ++ (c ++ (k ++ n)))).extractLsb' 37 8 = r ∧
      (r ++ (b ++ (c ++ (k ++ n)))).extractLsb' 0 28 = n := by bv_normalize
  obtain ⟨vb,vc,vk,vr,vn⟩ := top ((routineCount (pins xs).code (pins xs).extra).eval a) ((pins xs).accepted.eval a)
    ((pins xs).hasDeclared.eval a) ((regionCount (pins xs).code).eval a) ((pins xs).amount.eval a)
  rw [vb,vc,vk,vr,vn,fields_eq]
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
