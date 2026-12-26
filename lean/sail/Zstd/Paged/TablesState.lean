import Zstd.Sequence.Reuse
import Zstd.Paged.Compressed
import RegScript.ZstdSequences

/-! The sequence availability byte covers all three alphabets. Each
    table's log and rows survive literal parsing, including builds in
    the separate Huffman workspace. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Tables

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

def previousAt (prior : Zstd.SeqState) (i : Nat) : Option Zstd.SeqTable :=
  prior.tables.map (if i = 0 then Zstd.Tables.ll else if i = 1 then Zstd.Tables.of else Zstd.Tables.ml)

def previous (prior : Zstd.SeqState) (i : Nat) :=
  (previousAt prior i).map Zstd.SeqTable.toTable

def Prior (u : Registers) (work : Nat) (m : RAM) (prior : Zstd.SeqState) : Prop :=
  match prior.tables with
  | none => readLE m 1 (u 10+36) = 0
  | some tables => readLE m 1 (u 10+36) = 1 ∧
    Installed u work m 0 tables.ll.toTable ∧ Installed u work m 1 tables.of.toTable ∧
    Installed u work m 2 tables.ml.toTable

variable {domain : Nat → Prop} {u : Registers} {work : Nat} {m z : RAM} {prior : Zstd.SeqState}

theorem Prior.available (h : Prior u work m prior) (i : Nat) (index : i < 3) :
    Available u work m i (previous prior i) := by
  unfold Prior at h
  unfold previous previousAt
  cases old : prior.tables with
  | none => rw [old] at h; exact .empty h
  | some tables =>
    rw [old] at h
    obtain ⟨on,ll,off,ml⟩ := h
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact .saved on ll
    · exact .saved on off
    exact .saved on ml

theorem Prior.same (h : Prior u work m prior)
    (frame : ∀ i, u 10+12 ≤ i → i < u 10+37 → z i = m i)
    (rows : ∀ i, work ≤ i → i < work+5120 → z i = m i) : Prior u work z prior := by
  have on : readLE z 1 (u 10+36) = readLE m 1 (u 10+36) :=
    read_same _ _ fun i lo hi => frame i (by omega) (by omega)
  have keep {i : Nat} {t : Zstd.Table} (ok : i < 3) (row : Installed u work m i t) :
      Installed u work z i t := by
    have := tableBounds ok
    have size : 4 * 2^t.log ≤ Table.capacity i :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) row.limit)
    apply row.congr
    · intro p lo hi
      unfold tableLog at lo hi
      exact frame p (by omega) (by omega)
    exact fun p lo hi => rows p (by omega) (by omega)
  unfold Prior at h ⊢
  cases old : prior.tables with
  | none => rw [old] at h; exact on.trans h
  | some tables =>
    rw [old] at h
    dsimp only at h
    exact ⟨on.trans h.1,keep (by decide) h.2.1,keep (by decide) h.2.2.1,keep (by decide) h.2.2.2⟩

theorem region (h : Compressed domain u m work) (rom : Link.Rodata domain dataAddress rodata m)
    (below : dataAddress+rodata.length ≤ sp u-320) : Region domain u m work := by
  have := h.separate
  have := h.dest
  exact ⟨h.input,h.room,h.stack,rom,below,h.frame,h.header,h.base,h.above,
    fun i lo hi => h.table i lo (by omega),by omega,h.data,by omega⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Tables
