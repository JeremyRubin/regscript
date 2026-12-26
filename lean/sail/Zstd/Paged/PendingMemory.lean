import Zstd.Paged.Pending
import Zstd.Huffman.QueueZero

/-! The descriptor, source span and Huffman rows determine every
    remaining literal. Sequence spills may change the rest of RAM. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open Zstd.LiteralSource

variable {domain : Nat → Prop} {sp frame work lo hi n tag src : Nat}
  {m a : RAM} {data buf : ByteArray} {p rest : Pending}

theorem Pending.Plain.extent (h : Pending.Plain sp lo hi tag src m data)
    (i : Nat) (lt : i < data.size) :
    lo ≤ src + Literal.sourceStep tag i ∧ src + Literal.sourceStep tag i < hi := by
  have := h.start
  have last := h.stop
  unfold Literal.span at last
  unfold Literal.sourceStep
  split at last <;> split <;> omega

theorem Pending.Stored.same (h : p.Stored domain sp frame work lo hi m)
    (desc : ∀ i, sp+96 ≤ i → i < sp+188 → a i = m i)
    (header : ∀ i, frame ≤ i → i < frame+12 → a i = m i)
    (rows : ∀ i, work+5120 ≤ i → i < work+9216 → a i = m i)
    (bytes : ∀ i, lo ≤ i → i < hi → a i = m i) :
    p.Stored domain sp frame work lo hi a := by
  cases p with
  | coded tree width ss =>
    obtain ⟨idx,q⟩ := h
    exact ⟨idx,q.same (fun i l b => desc i (by omega) (by omega)) header rows bytes⟩
  | plain tag src data =>
    change Pending.Plain sp lo hi tag src m data at h
    change Pending.Plain sp lo hi tag src a data
    refine { h with
      pointer := (read_same _ _ fun i l b => desc i (by omega) (by omega)).trans h.pointer
      kind := (read_same _ _ fun i l b => desc i (by omega) (by omega)).trans h.kind
      count := (read_same _ _ fun i l b => desc i (by omega) (by omega)).trans h.count
      bytes := ?_ }
    intro i lt
    obtain ⟨l,b⟩ := h.extent i lt
    exact (bytes _ l b).trans (h.bytes i lt)

theorem Pending.Stored.count (h : p.Stored domain sp frame work lo hi m) :
    readLE m 4 (sp+108) = p.count := by
  cases p with
  | coded =>
    obtain ⟨_,q⟩ := h
    exact q.count
  | plain tag src data => exact Pending.Plain.count h

theorem Pending.Stored.zero (h : p.Stored domain sp frame work lo hi m) :
    ∃ rest, p.take 0 = some (.empty,rest) ∧ rest.Stored domain sp frame work lo hi m := by
  cases p with
  | coded tree width ss =>
    obtain ⟨idx,q⟩ := h
    obtain ⟨tail,eq,after⟩ := q.zero .empty
    exact ⟨.coded tree width tail,by rw [take,eq]; rfl,idx,after⟩
  | plain tag src data =>
    exact ⟨.plain tag src data,by simp [take,Literal.sourceStep],h⟩

theorem Pending.Plain.tail (h : Pending.Plain sp lo hi tag src m data) (fits : n ≤ data.size)
    (ptr : readLE a 8 (sp+96) = src + Literal.sourceStep tag n)
    (kind : readLE a 4 (sp+104) = tag) (count : readLE a 4 (sp+108) = data.size-n)
    (bytes : ∀ i, lo ≤ i → i < hi → a i = m i) :
    Pending.Plain sp lo hi tag (src + Literal.sourceStep tag n) a
      (data.extract n data.size) := by
  have := h.start
  have stop := h.stop
  have := h.small
  have len : (data.extract n data.size).size = data.size-n := by simp
  refine ⟨by omega,?_,h.plain,by omega,ptr,kind,count.trans len.symm,?_⟩
  · unfold Literal.span at stop
    rw [len]
    unfold Literal.span Literal.sourceStep
    split at stop <;> split <;> omega
  intro i lt
  have ok : n + i < data.size := by omega
  obtain ⟨l,b⟩ := h.extent (n + i) ok
  have eq : src + Literal.sourceStep tag n + Literal.sourceStep tag i =
      src + Literal.sourceStep tag (n + i) := by unfold Literal.sourceStep; split <;> omega
  rw [eq,bytes _ l b,h.bytes _ ok,ByteArray.getElem_extract]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
