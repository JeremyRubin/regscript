import Zstd.Huffman.SequenceHead
import Zstd.Huffman.StreamsState

/-! One byte for counts below 128. The high bit selects a one-
    or two-byte extension, with the number of bytes checked before
    either load. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Sequences

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

structure Counted (u t : Registers) (input : ByteArray) (base n : Nat) : Prop
    extends Base u t base n where
  modes : t 20 = base+width input
  left : t 18 = input.size-width input
  count : t 26 = number input

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u v t r : Registers}
  {a : RAM} {input : ByteArray} {base n count start table emit fuel : Nat}

private theorem pairValues (op : Alu) (t : Registers) (lo : Nat) :
    let r := countPair op t lo
    r 26 = op.plus (op.join (op.left (t 26) 8) lo) (2^64-32768) ∧
    r 20 = t 20 ∧ r 18 = t 18 ∧ ∀ i, i ∉ [11,12,18,20,26] → r i = t i := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [countPair,put,free,↓reduceIte]

private theorem tripleValues (op : Alu) (t : Registers) (hi lo : Nat) :
    let r := countTriple op t hi lo
    r 26 = op.plus (op.join (op.left hi 8) lo) (op.plus 32768 (2^64-256)) ∧
    r 20 = t 20 ∧ r 18 = t 18 ∧ ∀ i, i ∉ [11,12,18,20,26] → r i = t i := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [countTriple,put,free,↓reduceIte]

private theorem tripleBias {bytes : Nat} (small : bytes < 65536) :
    rv.plus bytes (rv.plus 32768 (2^64-256)) = 32512+bytes := by
  rw [show rv.plus 32768 (2^64-256) = 32512 from rfl]
  simp only [rv,add]
  omega

private theorem pairBias {x y : Nat} (hi : x < 256) (wide : 128 ≤ x) (lo : y < 256) :
    rv.plus (rv.join (rv.left x 8) y) (2^64-32768) = (x-128)*256+y := by
  change add ((slli x 8) ||| y) _ = _
  rw [slli,Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (show y < 2^8 from lo),Nat.shiftLeft_eq,add]
  omega

private theorem tripleResult (input : ByteArray) (triple : Zstd.byteAt input 0 = 255) :
    rv.plus (rv.join (rv.left (Zstd.byteAt input 2) 8) (Zstd.byteAt input 1))
      (rv.plus 32768 (2^64-256)) = number input := by
  have small : Zstd.little input 1 2 < 65536 := by
    have : Zstd.byteAt input 1 < 256 := UInt8.toNat_lt _
    have : Zstd.byteAt input 2 < 256 := UInt8.toNat_lt _
    simp only [Zstd.little,Nat.reduceAdd]
    omega
  rw [number]
  simp only [triple,Nat.reduceLT,↓reduceIte]
  rw [show Zstd.byteAt input 2 = Zstd.byteAt input (1+1) from rfl,Streams.joined input 1]
  exact tripleBias small

private theorem pairResult (first : t 26 = Zstd.byteAt input 0)
    (wide : 128 ≤ Zstd.byteAt input 0) (two : Zstd.byteAt input 0 ≠ 255) :
    rv.plus (rv.join (rv.left (t 26) 8) (Zstd.byteAt input 1)) (2^64-32768) = number input := by
  have hi : Zstd.byteAt input 0 < 256 := UInt8.toNat_lt _
  have lo : Zstd.byteAt input 1 < 256 := UInt8.toNat_lt _
  rw [first,number]
  rw [if_neg (by omega),if_neg two]
  exact pairBias hi wide lo

theorem extended (code : CountCode (loadLinked text 0) start table)
    (image : Link.Image text) (h : Entry domain u v a input base n)
    (regs : Base u t base n) (wide : 128 ≤ Zstd.byteAt input 0)
    (first : t 26 = Zstd.byteAt input 0) (data : t 11 = base+1)
    (modes : t 20 = base+width input) (left : t 18 = input.size-width input)
    (room : width input ≤ input.size)
    (hit : Link.AtPC text domain s fuel
      (if Zstd.byteAt input 0 ≠ 255 then start+385 else start+260) t a) :
    ∃ k r, Counted u r input base n ∧ Link.AtPC text domain s k (start+139) r a := by
  have := h.top
  have low : 1 < input.size := by
    simp only [width,if_neg (by omega : ¬ Zstd.byteAt input 0 < 128)] at room
    split at room <;> omega
  obtain ⟨one,lo⟩ := h.load 1 low
  by_cases triple : Zstd.byteAt input 0 = 255
  · rw [if_neg (fun ne => ne triple)] at hit
    have long : width input = 3 := by simp [width,triple]
    obtain ⟨two,hi⟩ := h.load 2 (by omega)
    obtain ⟨value,mode,le,keep⟩ := tripleValues rv t (Zstd.byteAt input 2) (Zstd.byteAt input 1)
    refine ⟨fuel+8,_,⟨regs.keep keep,mode.trans modes,le.trans left,
      value.trans (tripleResult input triple)⟩,?_⟩
    apply hit.then_segment image (by decide)
    rw [code.triple,regs.head,show rv.plus base 2 = base+2 from Nat.mod_eq_of_lt (by omega),
      show rv.plus base 1 = base+1 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load two hi (Link.Reaches.load one lo (Link.Reaches.tail _ _ _ _))
  rw [if_pos triple] at hit
  obtain ⟨value,mode,le,keep⟩ := pairValues rv t (Zstd.byteAt input 1)
  refine ⟨fuel+6,_,⟨regs.keep keep,mode.trans modes,le.trans left,
    value.trans (pairResult first wide triple)⟩,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.pair,data,show rv.plus (base+1) 0 = base+1 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load one lo (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Sequences
