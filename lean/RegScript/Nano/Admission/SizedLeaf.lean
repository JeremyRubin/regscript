import RegScript.Nano.Admission.SizedSha
import RegScript.Nano.Admission.Candidate

namespace RegScript.NanoBase.SizedLeaf
open Std.Tactic.BVDecide ShaMessage CompiledMerkle SizedSha

private def prefixBytes := let t := Hash.sha256 "TapLeaf".toUTF8.data.toList; t++t++[0xda]
private def header (n : Length) (k : Nat) := (List.range k).map fun i => BVExpr.extract (8*i) 8 n

private theorem header_eq (n : Length) (k : Nat) (a : BVExpr.Assignment) :
    (header n k).map (byte a) = Host.le k (n.eval a).toNat := by
  simp only [header,Host.le,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i _
  apply UInt8.toNat_inj.mp
  change ((n.eval a).extractLsb' (8*i) 8).toNat = (((n.eval a).toNat >>> (8*i))%256)
  rw [BitVec.extractLsb'_toNat]

private def capacity (n : Length) (xs : List ByteExpr) :=
  let short := header n 1 ++ xs ++ List.replicate 4 (literal 0)
  let middle := (literal 253 :: header n 2) ++ xs ++ List.replicate 2 (literal 0)
  let long := (literal 254 :: header n 4) ++ xs
  Candidate.choose (atLeast 65536 n) long (Candidate.choose (atLeast 253 n) middle short)

private theorem capacity_eq (xs : List ByteExpr) (n : Length) (a : BVExpr.Assignment) :
    let num := (n.eval a).toNat
    (capacity n xs).map (byte a) =
      Host.compact num ++ xs.map (byte a) ++ List.replicate (5-(Host.compact num).length) 0 := by
  let num := (n.eval a).toNat
  have room : num < 4294967296 := (n.eval a).isLt
  have lengths : ∀ k, (header n k).length = k := fun k => by simp [header]
  have lit (b : UInt8) : byte a (literal b) = b := rfl
  unfold capacity
  rw [Candidate.choose_eq _ _ _ _ (by simp [Candidate.choose,lengths,List.length_zipWith]; omega),
    Candidate.choose_eq _ _ _ _ (by simp [lengths]; omega), atLeast_eq,atLeast_eq]
  simp only [List.map_append,List.map_cons,List.map_replicate,header_eq,lit,decide_eq_true_eq]
  change (if 65536 ≤ num then _ else if 253 ≤ num then _ else _) = _
  by_cases tiny : num<253
  · have middle : num < 65536 := by omega
    simp [Host.compact,Host.le,show (n.eval a).toNat<253 from tiny, Nat.not_le_of_gt tiny,Nat.not_le_of_gt middle]
  · by_cases medium : num<65536
    · simp [Host.compact,Host.le,tiny,medium,Nat.le_of_not_lt tiny,Nat.not_le_of_gt medium,num] at *
    · simp [Host.compact,Host.le,tiny,medium,Nat.le_of_not_lt medium,room,num] at *

private def used (n : Length) : Length :=
  let size := HeaderFacts.select (atLeast 65536 n) (.const 70)
    (HeaderFacts.select (atLeast 253 n) (.const 68) (.const 66))
  .bin n .add size

private theorem used_eq (n : Length) (a : BVExpr.Assignment) (bound : (n.eval a).toNat ≤ 4000000) :
    ((used n).eval a).toNat = prefixBytes.length + (Host.compact (n.eval a).toNat).length + (n.eval a).toNat := by
  let num := (n.eval a).toNat
  have fits : num<4294967296 := by omega
  have pre : prefixBytes.length=65 := by simp [prefixBytes,Hash.sha256_length]
  rw [pre]
  simp only [used,BVExpr.eval_bin,BVBinOp.eval_add,HeaderFacts.select_eq,atLeast_eq,decide_eq_true_eq]
  by_cases big : 65536 ≤ num
  · have mid : ¬num<253 := by omega
    simp [big,mid,Nat.not_lt_of_ge big,Host.compact,Host.le,num,fits] at *
    omega
  · by_cases tiny : num<253 <;>
      simp [big,tiny,Nat.lt_of_not_ge big,Nat.le_of_not_lt,Nat.not_le_of_gt,Host.compact,Host.le,num] at * <;> omega

/-- Encode the live CompactSize by shifting only the payload lanes.
All three admissible header widths enter a single SHA graph. -/
def hash (payload : List ByteExpr) (length : Length) :=
  SizedSha.digestBytes (prefixBytes.map literal ++ capacity length payload) (used length)

theorem hash_length (payload : List ByteExpr) (length : Length) : (hash payload length).length = 32 := by
  simp [hash,SizedSha.digestBytes]

theorem hash_eq (payload : List ByteExpr) (length : Length) (a : BVExpr.Assignment)
    (fits : (length.eval a).toNat ≤ payload.length) (bound : (length.eval a).toNat ≤ 4000000) :
    (hash payload length).map (byte a) =
      Candidate.tapLeaf ((payload.map (byte a)).take (length.eval a).toNat) := by
  let n := (length.eval a).toNat
  let xs := payload.map (byte a)
  let pre := prefixBytes ++ Host.compact n
  have cap := capacity_eq payload length a
  have len := congrArg List.length cap
  simp only [List.length_map,List.length_append,List.length_replicate] at len
  have total : ((used length).eval a).toNat ≤ (prefixBytes.map literal ++ capacity length payload).length := by
    rw [used_eq _ _ bound]
    simp only [List.length_append,List.length_map,len]
    omega
  rw [hash,SizedSha.digestBytes_eq _ _ a total,used_eq _ _ bound,List.map_append,List.map_map,cap]
  have cod : xs.length = payload.length := by simp [xs]
  have truncate : (xs.take n).length = n := by simp [xs,Nat.min_eq_left fits,n]
  change Hash.sha256 ((prefixBytes.map (fun b => byte a (literal b)) ++ (Host.compact n ++ xs ++ _)).take
    (prefixBytes.length+(Host.compact n).length+n)) = _
  have plain : prefixBytes.map (fun b => byte a (literal b)) = prefixBytes := List.map_id _
  rw [plain]
  have arrange (extra : Bytes) : prefixBytes ++ (Host.compact n ++ xs ++ extra) = pre ++ (xs ++ extra) := by
    simp [pre,List.append_assoc]
  rw [arrange,← show pre.length = prefixBytes.length+(Host.compact n).length by simp [pre],List.take_append]
  simp only [List.take_of_length_le (by omega : pre.length≤pre.length+n),Nat.add_sub_cancel_left,
    List.take_append_of_le_length (show n≤xs.length by omega)]
  unfold Candidate.tapLeaf Host.tagged Host.varBytes
  rw [truncate]
  simp [pre,prefixBytes,List.append_assoc,n,xs]

end RegScript.NanoBase.SizedLeaf
