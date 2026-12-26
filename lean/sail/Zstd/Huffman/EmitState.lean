import Zstd.Huffman.EmitCode
import RegScript.ZstdEntropy

/-! A resident lookup needs only the frame header and the populated
    prefix of the 2048 halfword table. The destination is contiguous. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}
  {input old output : ByteArray} {lookup : Nat → Option Zstd.Code}
  {work frame dst log n left used fuel : Nat}

def CodesAt (m : RAM) (work : Nat) (lookup : Nat → Option Zstd.Code) (log : Nat) : Prop :=
  ∀ i < 2^log, ∃ c, lookup i = some c ∧ c.bits.toNat ≤ log ∧
    readLE m 2 (work+5120+2 * i) = c.symbol.toNat*256+c.bits.toNat

structure CodeTable (domain : Nat → Prop) (m : RAM) (frame work : Nat)
    (lookup : Nat → Option Zstd.Code) (log : Nat) : Prop where
  positive : 0 < log
  short : log ≤ 11
  header : frame+12 ≤ 2^64
  space : work+9216 ≤ 2^64
  frameMap : Mapped domain 12 frame
  tableMap : Mapped domain (2*2^log) (work+5120)
  depth : readLE m 4 (frame+8) = log
  base : readLE m 8 frame = work
  codes : CodesAt m work lookup log

theorem CodeTable.same (h : CodeTable domain m frame work lookup log)
    (header : ∀ i, frame ≤ i → i < frame+12 → a i = m i)
    (rows : ∀ i, work+5120 ≤ i → i < work+9216 → a i = m i) :
    CodeTable domain a frame work lookup log := by
  refine { h with
    depth := (read_same _ _ fun i lo hi => header i (by omega) (by omega)).trans h.depth
    base := (read_same _ _ fun i lo hi => header i lo (by omega)).trans h.base
    codes := ?_ }
  intro i hi
  have cap : 2^log ≤ 2048 := Nat.pow_le_pow_right (by decide) h.short
  obtain ⟨c,get,bits,read⟩ := h.codes i hi
  exact ⟨c,get,bits,(read_same _ _ fun j lo end' => rows j (by omega) (by omega)).trans read⟩

structure OutputSpan (domain : Nat → Prop) (frame work dst n : Nat) : Prop where
  fits : dst+n < 2^64
  mapped : Mapped domain n dst
  away : dst+n ≤ frame ∨ frame+12 ≤ dst
  separate : dst+n ≤ work+5120 ∨ work+9216 ≤ dst

theorem OutputSpan.slice (h : OutputSpan domain frame work dst n)
    (offset size : Nat) (inside : offset+size ≤ n) :
    OutputSpan domain frame work (dst+offset) size := by
  obtain ⟨fits,mem,frameOk,workOk⟩ := h
  exact ⟨by omega,fun i lo hi => mem i (by omega) (by omega),by omega,by omega⟩

structure Appended (old output : ByteArray) (m : RAM) (dst n : Nat) : Prop where
  size : output.size = old.size+n
  prior : output.extract 0 old.size = old
  bytes : ∀ i < n, output[old.size + i]? = some (m (dst + i))

theorem Appended.same (h : Appended old output m dst n)
    (kept : ∀ i < n, a (dst + i) = m (dst + i)) : Appended old output a dst n :=
  ⟨h.size,h.prior,fun i hi => (h.bytes i hi).trans (congrArg some (kept i hi).symm)⟩

theorem Appended.cons {x : UInt8} (head : m dst = x)
    (tail : Appended (old.push x) output m (dst+1) n) :
    Appended old output m dst (n+1) := by
  have size := tail.size
  have prior := tail.prior
  rw [ByteArray.size_push] at size prior
  refine ⟨by omega,?_,?_⟩
  · have sub := congrArg (fun a : ByteArray => a.extract 0 old.size) prior
    rw [ByteArray.extract_extract,Nat.zero_add,Nat.zero_add,Nat.min_eq_left (by omega)] at sub
    rw [sub]
    apply ByteArray.ext
    rw [ByteArray.data_extract,ByteArray.data_push]
    change (old.data.push x).extract 0 old.data.size = old.data
    simp
  intro i hi
  cases i with
  | zero =>
    have byte := congrArg (fun a : ByteArray => a[old.size]?) prior
    rw [getElem?_pos _ _ (by rw [ByteArray.size_extract]; omega),
      ByteArray.getElem_extract,getElem?_pos _ _ (by rw [ByteArray.size_push]; omega)] at byte
    simp only [Nat.zero_add] at byte
    rw [Nat.add_zero,Nat.add_zero,head,getElem?_pos _ _ (by omega),byte]
    exact congrArg some (Array.getElem_push_eq (xs := old.data) (x := x))
  | succ i =>
    have got := tail.bytes i (by omega)
    rw [ByteArray.size_push,show old.size+1 + i = old.size+(i+1) by omega,
      show dst+1 + i = dst+(i+1) by omega] at got
    exact got

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
