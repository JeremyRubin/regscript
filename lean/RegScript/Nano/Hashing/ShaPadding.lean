import RegScript.Nano.Program.CompiledMerkle

namespace RegScript.NanoBase.SizedSha
open Std.Tactic.BVDecide CompiledMerkle ShaMessage

abbrev Length := BVExpr 32

/-- Compare a live uint32 with a compile-time offset, including offsets
beyond the largest representable input. -/
def atLeast (limit : Nat) (x : Length) : Bit :=
  if limit ≤ 2^32 then
    .extract 32 1 (.bin (.append (.const 0#1) x rfl : BVExpr 33) .add (.const (BitVec.ofNat 33 (2^32-limit))))
  else .const 0

theorem atLeast_eq (limit : Nat) (x : Length) (a : BVExpr.Assignment) :
    flag a (atLeast limit x) = decide (limit ≤ (x.eval a).toNat) := by
  have room := (x.eval a).isLt
  unfold atLeast
  split
  · rename_i bound
    let v : BitVec 33 := (0#1 ++ x.eval a)+BitVec.ofNat 33 (2^32-limit)
    change (v.extractLsb' 32 1).getLsbD 0 = _
    rw [BitVec.getLsbD_extractLsb']
    change v.getLsbD 32 = _
    rw [BitVec.getLsbD_succ_last]
    change decide (2^32 ≤ ((0#1 ++ x.eval a).toNat + (2^32-limit)%2^33)%2^33) = _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.toNat_append,BitVec.toNat_ofNat,Nat.zero_mod,Nat.zero_shiftLeft,Nat.zero_or]
    omega
  · simp [flag,show ¬limit≤(x.eval a).toNat by omega]

def blocks (length : Nat) := (length+72)/64
private def zeros (length : Nat) := (119-length%64)%64

theorem extent (n : Nat) : n+1+zeros n+8 = 64*blocks n := by unfold zeros blocks; omega

def padded (bs : Bytes) := bs ++ Sha256Frame.suffix bs.length

theorem size_padded (bs : Bytes) : (padded bs).length = 64*blocks bs.length := by
  simp [padded,Sha256Frame.suffix,← extent,zeros,Nat.add_assoc]; omega

private def tailByte (length : Length) (i : Nat) : ByteExpr :=
  let bits : BVExpr 64 := .append (.const 0#29) (.append length (.const 0#3) rfl) rfl
  .extract (8*(63-i)) 8 bits

private theorem tail_eq (length : Length) (i : Nat) (a : BVExpr.Assignment) :
    byte a (tailByte length i) = UInt8.ofNat ((8*(length.eval a).toNat) >>> (8*(63-i))) := by
  apply UInt8.toNat_inj.mp
  change ((0#29 ++ (length.eval a ++ 0#3)).extractLsb' (8*(63-i)) 8).toNat =
    (((8*(length.eval a).toNat) >>> (8*(63-i)))%256)
  have wide : (0#29 ++ (length.eval a ++ 0#3)).toNat = 8*(length.eval a).toNat := by
    rw [BitVec.toNat_append,BitVec.toNat_append]
    change (0 <<< 35 ||| ((length.eval a).toNat <<< 3 ||| 0)) = _
    simp [Nat.shiftLeft_eq,Nat.mul_comm]
  rw [BitVec.extractLsb'_toNat,wide]

/-- Every position has at most two live-length comparisons for the data
and marker. Only final-block bytes 56 through 63 can carry length bits. -/
def wireByte (payload : Array ByteExpr) (len : Length) (block off : Nat) : ByteExpr :=
  let index := 64*block+off
  let tail := if 56≤off then mux (atLeast (64*(block+1)-8) len) (literal 0) (tailByte len off) else literal 0
  mux (atLeast (index+1) len) (payload[index]?.getD (literal 0))
    (mux (atLeast index len) (literal 0x80) tail)

private def dataByte (bs : Bytes) (n block off : Nat) : UInt8 :=
  let i := 64*block+off
  if i<n then bs[i]?.getD 0 else if i=n then 128 else
  if 56≤off ∧ n<64*(block+1)-8 then UInt8.ofNat ((8*n) >>> (8*(63-off))) else 0

private theorem wire_eq (payload : List ByteExpr) (len : Length) (block off : Nat) (a : BVExpr.Assignment) :
    byte a (wireByte payload.toArray len block off) = dataByte (payload.map (byte a)) (len.eval a).toNat block off := by
  let i := 64*block+off
  let n := (len.eval a).toNat
  have data : byte a (payload.toArray[i]?.getD (literal 0)) = ((payload.map (byte a))[i]?).getD 0 := by
    simp only [List.getElem?_toArray,List.getElem?_map]
    cases payload[i]? <;> rfl
  have lit (b : UInt8) : byte a (literal b) = b := rfl
  unfold wireByte dataByte
  dsimp only
  rw [mux_eq,atLeast_eq,mux_eq,atLeast_eq]
  change (if decide (i+1≤n) then _ else if decide (i≤n) then _ else _) = if i<n then _ else if i=n then _ else _
  by_cases before : i<n
  · rw [if_pos (by simpa using (show i+1≤n by omega)),if_pos before]; exact data
  · rw [if_neg (by simp; omega),if_neg before]
    by_cases eq : i=n
    · simp [eq,byte,literal]
    · rw [if_neg (by simp; omega),if_neg eq]
      by_cases finish : 56≤off
      · simp only [finish,if_true,true_and,mux_eq,atLeast_eq,lit,tail_eq,decide_eq_true_eq]
        by_cases last : n<64*(block+1)-8 <;> simp [last,Nat.le_of_not_gt,Nat.not_le_of_gt,n] at *
      · simp [finish,lit]

private theorem trailing (n block off : Nat) (offLt : off<64) (active : block<blocks n) (past : n<64*block+off) :
    let i := 64*block+off-n-1
    ((List.replicate (zeros n) (0 : UInt8) ++ ((List.range 8).map fun k => UInt8.ofNat ((8*n) >>> (8*k))).reverse)[i]?).getD 0 =
      if 56≤off ∧ n<64*(block+1)-8 then UInt8.ofNat ((8*n) >>> (8*(63-off))) else 0 := by
  let i := 64*block+off-n-1
  let z := zeros n
  have size := extent n
  change n+1+z+8 = 64*blocks n at size
  change ((List.replicate z (0 : UInt8) ++ _)[i]?).getD 0 = _
  by_cases before : i<z
  · have notLast : ¬(56≤off ∧ n<64*(block+1)-8) := by unfold blocks at *; dsimp [i] at before; omega
    rw [if_neg notLast,List.getElem?_append_left (by simpa using before),List.getElem?_replicate_of_lt before]
    rfl
  · have last : 56≤off ∧ n<64*(block+1)-8 := by unfold blocks at *; dsimp [i] at before; omega
    have index : (i-z)+(63-off)+1=8 := by dsimp [i,z] at *; unfold blocks at *; omega
    rw [if_pos last,List.getElem?_append_right (by simp; omega),List.length_replicate,
      List.getElem?_reverse' (j := 63-off) (by simpa using index),List.getElem?_map,
      List.getElem?_range (by omega : 63-off<8)]
    rfl

theorem wireByte_eq (payload : List ByteExpr) (len : Length) (block off : Nat) (a : BVExpr.Assignment)
    (fits : (len.eval a).toNat ≤ payload.length) (active : block < blocks (len.eval a).toNat) (offLt : off<64) :
    let source := (payload.map (byte a)).take (len.eval a).toNat
    byte a (wireByte payload.toArray len block off) = ((padded source)[64*block+off]?).getD 0 := by
  let n := (len.eval a).toNat
  let i := 64*block+off
  let xs := payload.map (byte a)
  have count : (xs.take n).length = n := by simp [xs,n,Nat.min_eq_left fits]
  rw [wire_eq]
  change dataByte xs n block off = ((padded (xs.take n))[i]?).getD 0
  unfold padded
  rw [count]
  by_cases before : i<n
  · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt before]
    exact (if_pos before : dataByte xs n block off = _)
  · rw [List.getElem?_append_right (by omega),count]
    unfold dataByte
    rw [if_neg before,Sha256Frame.suffix]
    by_cases end_ : i=n
    · simp [end_,i] at *
    · rw [if_neg end_]
      have pos : i-n=(i-n-1)+1 := by omega
      rw [pos,List.getElem?_cons_succ]
      exact (trailing n block off offLt active (by omega)).symm

end RegScript.NanoBase.SizedSha
