import Zstd.Paged.HeaderCoded
import Zstd.Paged.CodedFresh

/-! The encoded weight prefix consumes either the FSE treeResult or the
    packed digit pairs. All four canonical-tree checks precede use of the
    remaining stream bytes. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Header

open Verifier Block
open Coded (bytes)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 70000

variable {domain : Nat → Prop} {s : Cpu} {u t v j : Registers} {m a z : RAM}
  {fuel work pc base n : Nat} {prior tree : Option Zstd.Huffman}



open Block.LastWeight
open Classical

def treeOf (ws : List Nat) : Zstd.Huffman :=
  ⟨log ws, (List.range' 1 (log ws)).flatMap fun w =>
    (full ws).zipIdx.filterMap fun (v, s) =>
      if v = w then some (Zstd.weightSize w, Zstd.Code.mk s.toUInt8 (log ws+1-w).toUInt8)
      else none⟩

def treeResult (input : ByteArray) (size : Nat) (ws : List Nat) :
    Option (Zstd.Huffman × ByteArray) := do
  guard (ws.all (· ≤ 11))
  guard (0 < Histogram.sum ws ∧ Histogram.sum ws < 2048)
  guard (gap ws = 2^(gap ws).log2)
  guard (2 ≤ ones ws ∧ ones ws%2 = 0)
  return (treeOf ws,input.extract (size+1) input.size)

private theorem checks (input : ByteArray) (size : Nat) (ws : List Nat) :
    treeResult input size ws =
      if Histogram.valid ws ∧ LastWeight.valid ws then
        some (treeOf ws,input.extract (size+1) input.size) else none := by
  unfold Histogram.valid LastWeight.valid treeResult guard
  by_cases weights : ws.all (· ≤ 11)
  · by_cases total : 0 < Histogram.sum ws ∧ Histogram.sum ws < 2048
    · by_cases power : gap ws = 2^(gap ws).log2
      · simp only [if_pos power]
        by_cases count : 2 ≤ ones ws ∧ ones ws%2 = 0
        · rw [if_pos (show (ws.all (· ≤ 11) ∧ 0 < Histogram.sum ws ∧ Histogram.sum ws < 2048) ∧ _ from
            ⟨⟨weights,total⟩,power,count⟩)]
          rw [if_pos weights,if_pos total,if_pos count]; rfl
        rw [if_pos weights,if_pos total,if_neg count,if_neg (fun h => count h.2.2)]
        rfl
      simp [weights,total,power]
    simp [weights,total]
  simp [weights]

def ReadWeightsEq := ∀ input, Zstd.readWeights Zstd.wireBuildFse Zstd.bitRead input =
    (Coded.start input).bind Coded.weightLoop

private theorem digits (m : RAM) (p h : Nat) :
    ((List.range (h-127)).map fun i =>
      let pair := Zstd.byteAt (bytes m p ((h-127+1)/2)) (i/2)
      if i%2 = 0 then pair/16 else pair%16) =
    (List.range (h-127)).map (Nibbles.weight m p) := by
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [bytes.get _ _ _ _ (by omega)]
  rfl

def treeSize (m : RAM) (p : Nat) := Coded.span (readLE m 1 p)+1

theorem readTree (read : ReadWeightsEq) (m : RAM) (p n : Nat) :
    Zstd.readHuffman Zstd.wireBuildFse Zstd.bitRead (bytes m p n) =
      (Coded.weights m p n).bind (fun ws =>
        if Histogram.valid ws ∧ LastWeight.valid ws then
          some (treeOf ws,bytes m (p+treeSize m p) (n-treeSize m p)) else none) := by
  let head := readLE m 1 p
  let span := Coded.span head
  rw [Zstd.readHuffman,le,Coded.weights]
  by_cases empty : n = 0
  · rw [if_neg (by omega),if_pos empty]
    rfl
  rw [if_pos (by omega),if_neg empty]
  change ((Zstd.slice (bytes m p n) 1 span).bind _) = _
  rw [slice]
  by_cases short : n-1 < span
  · rw [if_neg (by omega),if_pos short]
    rfl
  rw [if_pos (by omega),if_neg short,Option.bind_some]
  have finish (ws : List Nat) :
      treeResult (bytes m p n) span ws = if Histogram.valid ws ∧ LastWeight.valid ws then
        some (treeOf ws,bytes m (p+treeSize m p) (n-treeSize m p)) else none := by
    rw [checks,bytes.size,extract (Nat.le_refl _)]
    rfl
  rw [← funext finish]
  unfold ReadWeightsEq at read
  by_cases fse : readLE m 1 p < 128
  · simp only [if_pos fse,show span = head from if_pos fse,read]
    rfl
  simp only [if_neg fse,show span = (head-127+1)/2 from if_neg fse]
  rw [digits]
  rfl
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
