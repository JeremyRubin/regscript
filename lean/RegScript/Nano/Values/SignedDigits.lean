import RegScript.Nano.Values.RowDigits

namespace RegScript.NanoBase.RowWord
open Std.Tactic.BVDecide CompiledMerkle ValueProgram ShaMessage VM

private def signByte (negative : Bit) : ByteExpr := HeaderFacts.select negative (.const 128) (.const 0)

private theorem signByte_eq (neg : Bit) (a : BVExpr.Assignment) :
    byte a (signByte neg) = if flag a neg then 128 else 0 := by
  unfold signByte byte
  rw [HeaderFacts.select_eq]
  split <;> rfl

def chunks (w : Word) (neg : Bit) : Nat → Row
  | 0 => fixed [signByte neg]
  | d+1 =>
    let b : ByteExpr := .extract 0 8 w
    HeaderFacts.select (below w (.const 128)) (fixed [.bin b .or (signByte neg)])
      (HeaderFacts.select (below w (.const 256)) (fixed [b,signByte neg])
        (cons b (chunks (tail w) neg d)))

theorem chunksLength (v d : Nat) (neg : Bool) (fit : v<256^d) :
    (PolicyNumber.encodeMagnitude v neg).length≤d+1 := by
  induction d generalizing v with
  | zero =>
    have z : v=0 := by simpa using fit
    simp [z,PolicyNumber.encodeMagnitude]
  | succ d ih =>
    rw [PolicyNumber.encodeMagnitude.eq_def]
    by_cases h : v<128
    · simp [h]
    · by_cases k : v<256
      · simp [h,k]
      · simpa [h,k] using ih (v/256) (divFit v d fit)

theorem chunks_eq (w : Word) (neg : Bit) (a : BVExpr.Assignment) (d : Nat) (room : d≤8)
    (fit : (w.eval a).toNat<256^d) :
    read ((chunks w neg d).eval a)=PolicyNumber.encodeMagnitude (w.eval a).toNat (flag a neg) := by
  induction d generalizing w with
  | zero =>
    have z : (w.eval a).toNat=0 := by simpa using fit
    rw [chunks,fixed_eq [signByte neg] _ (by simp),z,PolicyNumber.encodeMagnitude.eq_def]
    simp [signByte_eq]
  | succ d ih =>
    let n := (w.eval a).toNat
    have low : byte a (.extract 0 8 w) = n.toUInt8 := rfl
    have signedLow : byte a (.bin (.extract 0 8 w) .or (signByte neg)) =
        n.toUInt8 ||| byte a (signByte neg) := rfl
    rw [chunks,HeaderFacts.select_eq,below_eq,PolicyNumber.encodeMagnitude.eq_def]
    change read (if decide (n<128) then _ else _) = if n<128 then _ else _
    by_cases small : n<128
    · simp only [small,if_true,decide_true,fixed_eq [.bin (.extract 0 8 w) .or (signByte neg)] _ (by simp),List.map_cons,List.map_nil,signedLow,signByte_eq]
      rfl
    · simp only [small,if_false,decide_false,Bool.false_eq_true,HeaderFacts.select_eq,below_eq]
      by_cases final : n<256
      · change read (if decide (n<256) then _ else _) = if n<256 then _ else _
        simp only [final,decide_true,if_true,fixed_eq [.extract 0 8 w,signByte neg] _ (by simp),List.map_cons,List.map_nil,low,signByte_eq]
        rfl
      · change read (if decide (n<256) then _ else _) = if n<256 then _ else _
        simp only [final,if_false,decide_false,Bool.false_eq_true]
        have smaller := divFit _ _ fit
        have recur := ih (tail w) (by omega) ((tail_eq w a).symm ▸ smaller)
        rw [tail_eq w a] at recur
        have cap : (read ((chunks (tail w) neg d).eval a)).length<520 := by
          rw [recur];have := chunksLength _ _ (flag a neg) smaller;omega
        rw [cons_eq _ _ _ cap,recur,low]

def signed (w : Word) : Row :=
  let neg := below (.const 0x7fffffffffffffff) w
  let abs := HeaderFacts.select neg (.bin (.un .not w) .add (.const 1)) w
  HeaderFacts.select (Field.nonzero w) (chunks abs neg 8) (literal [])

theorem signed_eq (w : Word) (a : BVExpr.Assignment) :
    read ((signed w).eval a)=CPolicyEncode.encodeBits (UInt64.ofBitVec (w.eval a)) := by
  let n := UInt64.ofBitVec (w.eval a)
  let neg := below (.const 0x7fffffffffffffff) w
  let abs := HeaderFacts.select neg (.bin (.un .not w) .add (.const 1)) w
  have sign : flag a neg=CPolicyEncode.negative n := by
    rw [below_eq,CPolicyEncode.negative]
    change decide (0x7fffffffffffffff<n.toNat)=decide (0x8000000000000000≤n.toNat)
    congr 1
  have mag : (abs.eval a).toNat=(CPolicyEncode.magnitude n).toNat := by
    rw [HeaderFacts.select_eq,sign,CPolicyEncode.magnitude];split
    · apply BitVec.toNat_inj.mpr
      change ~~~(w.eval a)+1=0-(w.eval a)
      bv_normalize
    · rfl
  rw [signed,HeaderFacts.select_eq,flag,Field.nonzero_eq,CPolicyEncode.encodeBits]
  change read (if decide (n.toNat≠0) then (chunks abs neg 8).eval a else _) = if n=0 then _ else _
  by_cases z : n=0
  · simp only [z,UInt64.toNat_zero,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,if_true]
    exact literal_eq _ _ (by decide)
  · have hz : n.toNat≠0 := fun h => z (UInt64.toNat.inj h)
    simp only [hz,ne_eq,not_false_eq_true,decide_true,if_true,z,if_false]
    rw [chunks_eq _ _ _ _ (by decide) (abs.eval a).isLt,mag,sign,CPolicyEncode.chunks_eq]

end RegScript.NanoBase.RowWord
