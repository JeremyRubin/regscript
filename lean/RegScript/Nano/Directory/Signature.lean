import RegScript.Nano.Directory.Bank
import RegScript.Nano.Directory.Spans

namespace RegScript.NanoBase.DirectorySignature
open Std.Tactic.BVDecide CompiledMerkle DirectoryBank CurveRoot ReleaseDirectory

/-- The ULEB, a three-byte little-endian lookahead and the remaining
live byte count. Only the selected extension must fit the live prefix. -/
def parse (field window available : Nat) : Option (Descriptor × Nat) := do
  let tag := field % 16
  let size := field / 16
  if tag ≠ 15 then return (⟨size,tag,0⟩,0)
  let ext := window % 256
  let arity := ext % 16
  let count := ext / 16
  guard (1 ≤ available ∧ (count ≠ 0 ∨ arity = 15))
  if count ≠ 15 then return (⟨size,arity,2^count-1⟩,1)
  let mask := window / 256 % 65536
  guard (3 ≤ available ∧ mask < 32768 ∧ (mask = 32767 ∨ mask &&& (mask+1) ≠ 0))
  return (⟨size,arity,mask⟩,3)

structure Output where
  valid : Bit
  length : Word
  arity : Word
  results : Word
  extra : Word

private def get (x : Word) (start len : Nat) (_h : len ≤ 32) : Word :=
  .extract 0 32 (.extract start len x)

private theorem get_eq (a : BVExpr.Assignment) (x : Word) (start len : Nat) (h : len ≤ 32) :
    ((get x start len h).eval a).toNat = (x.eval a).toNat / 2^start % 2^len := by
  have lt := Nat.lt_of_lt_of_le (Nat.mod_lt ((x.eval a).toNat / 2^start) (Nat.two_pow_pos len))
    (Nat.pow_le_pow_right (by decide) h)
  rw [get,BVExpr.eval_extract,BVExpr.eval_extract,BitVec.extractLsb'_toNat,BitVec.extractLsb'_toNat,
      Nat.shiftRight_zero,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt lt]

private def masks (count : Word) : Nat → Word
  | 0 => .const 0
  | n+1 => pick (le32 count (BitVec.ofNat 32 n)) (masks count n) (.const (BitVec.ofNat 32 (2^(n+1)-1)))

private theorem choose (x y : Word) (p : Bit) (a : BVExpr.Assignment) :
    ((pick p x y).eval a).toNat = if flag a p then (x.eval a).toNat else (y.eval a).toNat := by
  rw [pick_eq]; unfold flag; split <;> rfl

private theorem prefix_eq (a : BVExpr.Assignment) (count : Word) (n : Nat)
    (small : (count.eval a).toNat≤n) (fit : n≤15) :
    ((masks count n).eval a).toNat=2^(count.eval a).toNat-1 := by
  induction n with
  | zero => rw [show (count.eval a).toNat=0 from by omega]; rfl
  | succ n ih =>
    rw [masks,choose,le32_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    simp only [decide_eq_true_eq]
    split
    · exact ih (by omega) (by omega)
    · have bound : 2^(n+1) ≤ (2:Nat)^15 := Nat.pow_le_pow_right (by decide) fit
      rw [BVExpr.eval_const,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),show (count.eval a).toNat=n+1 by omega]

private def inv (p : Bit) : Bit := .un .not p
private def orBit (p q : Bit) : Bit := .bin p .or q
private def sparse (x : Word) : Bit :=
  inv (le32 (.bin x .and (.bin x .add (.const 1))) 0)

private theorem sparse_eq (a : BVExpr.Assignment) (x : Word) (small : (x.eval a).toNat<65536) :
    flag a (sparse x) = decide ((x.eval a).toNat &&& ((x.eval a).toNat+1) ≠ 0) := by
  have inv_eq (p : Bit) : flag a (inv p) = !(flag a p) := by simp [inv,flag]
  simp [sparse,inv_eq,le32_eq,BitVec.toNat_and,BitVec.toNat_add,Nat.mod_eq_of_lt (show (x.eval a).toNat + 1 < 4294967296 by omega)]

def stage (field window available : Word) : Output :=
  let tag := get field 0 4 (by decide)
  let arity := get window 0 4 (by decide)
  let count := get window 4 4 (by decide)
  let mask := get window 8 16 (by decide)
  let short := le32 tag 14
  let counted := le32 count 14
  let goodMask := band (inv (le32 available 2))
    (band (le32 mask 32767) (orBit (inv (le32 mask 32766)) (sparse mask)))
  let goodExt := band (inv (le32 available 0))
    (orBit (inv (le32 count 0)) (inv (le32 arity 14)))
  ⟨orBit short (band goodExt (orBit counted goodMask)),get field 4 28 (by decide),
    pick short tag arity,pick short (.const 0) (pick counted (masks count 15) mask),
    pick short (.const 0) (pick counted (.const 1) (.const 3))⟩

def read (p : Output) (a : BVExpr.Assignment) : Option (Descriptor × Nat) :=
  if flag a p.valid then some (⟨(p.length.eval a).toNat,(p.arity.eval a).toNat,(p.results.eval a).toNat⟩,
    (p.extra.eval a).toNat) else none

theorem stage_eq (a : BVExpr.Assignment) (field window available : Word) :
    read (stage field window available) a =
      parse (field.eval a).toNat (window.eval a).toNat (available.eval a).toNat := by
  let f := (field.eval a).toNat
  let w := (window.eval a).toNat
  let n := (available.eval a).toNat
  have bounded : f / 16 < 2^28 := by have := (field.eval a).isLt; unfold f; omega
  have counted := prefix_eq a (get window 4 4 (by decide)) 15 (by rw [get_eq]; omega) (by decide)
  have sparse_ := sparse_eq a (get window 8 16 (by decide)) (by rw [get_eq]; exact Nat.mod_lt _ (by decide))
  have inv_eq (p : Bit) : flag a (inv p) = !(flag a p) := by simp [inv,flag]
  have or_eq (p q : Bit) : flag a (orBit p q) = (flag a p || flag a q) := by simp [orBit,flag]
  simp only [read,stage,choose,band_eq,or_eq,inv_eq,le32_eq,sparse_,counted,get_eq,BVExpr.eval_const,
    Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  simp only [parse,Nat.reducePow,Nat.div_one,BitVec.reduceToNat]
  let c := w / 16 % 16
  let m := w / 256 % 65536
  have form (z : Nat) (q : Prop) : (z ≤ 32767 ∧ (¬z≤32766 ∨ q)) ↔ (z<32768 ∧ (z=32767 ∨ q)) := by by_cases h : q <;> simp [h] <;> omega
  simp only [←show f=(field.eval a).toNat from rfl,←show w=(window.eval a).toNat from rfl,
    ←show n=(available.eval a).toNat from rfl,Nat.mod_eq_of_lt bounded,show w%256/16=c by unfold c; omega,
    show w%256%16=w%16 by omega,←show c=w/16%16 from rfl,←show m=w/256%65536 from rfl,
    show f%16≤14 ↔ f%16≠15 by omega,show c≤14 ↔ c≠15 by unfold c; omega,show (¬c≤0) ↔ c≠0 by omega,
    show (¬w%16≤14) ↔ w%16=15 by omega,show (¬n≤0) ↔ 1≤n by omega,show (¬n≤2) ↔ 3≤n by omega,form]
  by_cases short : f%16≠15
  · simp [short]
  by_cases good : 1≤n ∧ (c≠0 ∨ w%16=15)
  · by_cases ct : c≠15
    · simp [short,good,ct,guard]
    · simp only [short,good,ct,if_false,false_or,true_and,guard,if_true,bind,pure,Option.bind_some]
      split <;> rfl
  · simp [short,good,guard,failure]

def encode (p : Output) : BVExpr 129 :=
  .append p.valid (.append p.extra (.append p.length (.append p.arity p.results rfl) rfl) rfl) rfl

def decode (x : BitVec 129) : Option (Descriptor × Nat) :=
  if x.getLsbD 128 then some (⟨(x.extractLsb' 64 32).toNat,(x.extractLsb' 32 32).toNat,
    (x.extractLsb' 0 32).toNat⟩,(x.extractLsb' 96 32).toNat) else none

theorem decode_encode (a : BVExpr.Assignment) (p : Output) :
    decode ((encode p).eval a) = read p a := by
  simp only [decode,encode,BVExpr.eval_append,read]
  rw [BitVec.getLsbD_append]
  simp only [show ¬128<128 by decide, if_false, Nat.sub_self]
  change (if flag a p.valid then _ else _) = _
  split
  · repeat' first
      | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
      | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    simp
  · rfl


def window (bs : List UInt8) : BitVec 32 :=
  0#8 ++ (bs[2]?.getD 0).toBitVec ++ (bs[1]?.getD 0).toBitVec ++ (bs[0]?.getD 0).toBitVec

private theorem window_byte (b : UInt8) (bs : List UInt8) :
    (window (b::bs)).toNat % 256 = b.toFin.val := by
  have p : (window (b::bs)).extractLsb' 0 8 = b.toBitVec := by
    unfold window
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    simp
  have n := congrArg BitVec.toNat p
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_zero] at n
  exact n

private theorem window_mask (b l h : UInt8) (bs : List UInt8) :
    (window (b::l::h::bs)).toNat / 256 % 65536 = l.toFin.val + 256*h.toFin.val := by
  have p : (window (b::l::h::bs)).extractLsb' 8 16 = h.toBitVec ++ l.toBitVec := by
    simp only [window,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, BitVec.getLsbD_append,
      if_neg (by omega), Nat.add_sub_cancel_left, BitVec.getLsbD_append, BitVec.getLsbD_append]
    split
    · rw [BitVec.getLsbD_append, if_pos (by omega)]
    · rw [BitVec.getLsbD_append, if_pos (by omega), if_neg (by omega)]
  have n := congrArg BitVec.toNat p
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,BitVec.toNat_append,
    ←Nat.shiftLeft_add_eq_or_of_lt l.toBitVec.isLt,Nat.shiftLeft_eq] at n
  rw [Nat.add_comm, Nat.mul_comm]
  exact n

theorem parse_take (field : Nat) (bs : List UInt8) (len : Nat) (fit : len ≤ bs.length) :
    parse field (window bs).toNat len =
      (DirectorySpans.extension field ((bs.take len).map UInt8.toFin)).map fun (d,tail) => (d,len-tail.length) := by
  by_cases short : field%16≠15
  · simp [DirectorySpans.extension,descriptor,short,parse,fit]
  have tag : field%16=15 := by omega
  cases len with
  | zero => simp [DirectorySpans.extension,descriptor,parse,tag,guard,failure,octet]
  | succ n =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at fit
      by_cases valid : 16 ≤ b.toNat ∨ b.toNat%16=15
      · by_cases counted : b.toNat/16≠15
        · simp [DirectorySpans.extension,descriptor,parse,tag,guard,failure,octet,window_byte,valid,counted,fit]
        · have ext : b.toNat/16=15 := by omega
          match n,bs with
          | 0, _ | 1, _::_ =>
            simp [DirectorySpans.extension,descriptor,parse,tag,guard,failure,octet,window_byte,ext]
          | n+2, l::h::tail =>
            simp only [List.length_cons,Nat.succ_le_succ_iff] at fit
            simp [DirectorySpans.extension,descriptor,parse,tag,guard,octet,window_byte,ext,valid,window_mask]
            split
            · simp [fit]; omega
            · rfl
          | _+1, [] | _+2, [_] => simp at fit
      · simp [DirectorySpans.extension,descriptor,parse,tag,guard,failure,octet,window_byte,valid]

theorem bounds {field bits len extra : Nat} {d : Descriptor} (small : field<2^32)
    (ok : parse field bits len = some (d,extra)) :
    d.size<2^32 ∧ d.arity<2^32 ∧ d.returns<2^32 ∧ extra≤len := by
  simp only [parse] at ok
  split at ok
  · cases ok; dsimp; omega
  simp only [guard,bind,failure] at ok
  split at ok
  · split at ok
    · cases ok; dsimp
      have exp : (2:Nat)^(bits%256/16) < 2^16 := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    split at ok
    · cases ok; dsimp; omega
    · contradiction
  · contradiction

end RegScript.NanoBase.DirectorySignature
