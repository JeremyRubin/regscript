import RegScript.Nano.Circuit.BitFacts
import RegScript.Nano.Values.ValueALU
import RegScript.CPolicyWord

namespace RegScript.NanoBase.RowWord
open Std.Tactic.BVDecide CompiledMerkle ValueProgram ShaMessage
abbrev Word := BVExpr 64

def little (v : Word) (n : Nat) : List ByteExpr := (List.range n).map fun i => .extract (8*i) 8 v

theorem little_eq (v : Word) (n : Nat) (a : BVExpr.Assignment) :
    (little v n).map (byte a)=(VM.bigEndian (v.eval a).toNat n).reverse := by
  simp only [little,VM.bigEndian,List.map_reverse,List.reverse_reverse,List.map_map]
  apply List.map_congr_left
  intro i _
  apply UInt8.toNat_inj.mp
  rfl

def below (v lim : Word) : Bit :=
  .extract 64 1 (.bin (Field.widen (.un .not v)) .add (Field.widen lim))

theorem below_eq (v lim : Word) (a : BVExpr.Assignment) :
    flag a (below v lim)=decide ((v.eval a).toNat<(lim.eval a).toNat) := by
  simp only [below,flag,Field.widen,BVExpr.eval_extract,BVExpr.eval_bin,BVExpr.eval_append,BVExpr.eval_un,
    BVExpr.eval_const,BVUnOp.eval_not,BVBinOp.eval_add]
  change _ = decide (v.eval a<lim.eval a)
  exact BitFacts.lt _ _

private def tagged (v : Word) (tag : UInt8) (n : Nat) : Row := fixed (ShaMessage.literal tag :: little v n)

private theorem tagged_eq (v : Word) (tag : UInt8) (n : Nat) (a : BVExpr.Assignment) (fit : n<520) :
    read ((tagged v tag n).eval a) = tag::(VM.bigEndian (v.eval a).toNat n).reverse := by
  rw [tagged,fixed_eq _ _ (by simp [little];omega),List.map_cons,little_eq];rfl

def compact (v : Word) : Row :=
  HeaderFacts.select (below v (.const 253)) (fixed [.extract 0 8 v])
    (HeaderFacts.select (below v (.const 65536)) (tagged v 253 2)
      (HeaderFacts.select (below v (.const 4294967296)) (tagged v 254 4) (tagged v 255 8)))

theorem compact_eq (v : Word) (a : BVExpr.Assignment) :
    read ((compact v).eval a) = ReleaseWords.compact (UInt64.ofBitVec (v.eval a)) := by
  unfold compact ReleaseWords.compact
  simp only [HeaderFacts.select_eq,below_eq,BVExpr.eval_const,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le]
  let w := (v.eval a).toNat
  change read (if decide (w<253) then _ else if decide (w<65536) then _ else if decide (w<4294967296) then _ else _) =
    if w<253 then _ else if w≤65535 then _ else if w≤4294967295 then _ else _
  by_cases small : w<253
  · simp only [small,decide_true,if_true,fixed_eq [.extract 0 8 v] a (by simp)]
    rfl
  · simp only [small,decide_false,Bool.false_eq_true,if_false]
    by_cases medium : w<65536
    · simp only [medium,decide_true,if_true,if_pos (show w≤65535 by omega),tagged_eq v 253 2 a (by decide)];rfl
    · simp only [medium,decide_false,Bool.false_eq_true,if_false,if_neg (show ¬w≤65535 by omega)]
      by_cases large : w<4294967296
      · simp only [large,decide_true,if_true,if_pos (show w≤4294967295 by omega),tagged_eq v 254 4 a (by decide)];rfl
      · simp only [large,decide_false,Bool.false_eq_true,if_false,if_neg (show ¬w≤4294967295 by omega),tagged_eq v 255 8 a (by decide)]
        rfl

/-- Reading at most eight live little-endian bytes is sufficient for every
word boundary. Shape and canonicality are checked separately. -/
def input (x : Row) : Word := ValueNumber.readPrefix x 8

theorem input_eq (v : Row) (a : BVExpr.Assignment) :
    ((input v).eval a)=BitVec.ofNat 64 (VM.unsigned ((read (v.eval a)).take 8).reverse) := ValueNumber.prefix_eq ..

end RegScript.NanoBase.RowWord
