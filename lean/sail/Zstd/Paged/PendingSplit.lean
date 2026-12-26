import RegScript.Zstd.Sequence.Cursors
import Zstd.Paged.Pending

/-! Split the wire result at a literal request. In particular a bad
    stream cannot turn into a good one by being read in fragments. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open Zstd.LiteralSource

variable {domain : Nat → Prop} {sp frame work lo hi n tag src : Nat}
  {m a : RAM} {data buf : ByteArray} {p rest : Pending}

def Pending.Valid : Pending → Prop
  | .plain .. => True
  | .coded _ _ ss => ∀ s ∈ ss, backed s

theorem Pending.Stored.valid (h : p.Stored domain sp frame work lo hi m) : p.Valid := by
  cases p with
  | plain => trivial
  | coded tree width ss =>
    obtain ⟨idx,q⟩ := h
    intro s mem input offset plain
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,_,_,_,eq,_⟩ := q.slots i s atI
    rw [eq] at plain
    contradiction

theorem Pending.Valid.size (h : p.Valid) (eq : p.drain = some buf) : buf.size = p.count := by
  cases p with
  | plain =>
    simp only [drain,Option.some.injEq] at eq
    subst buf
    rfl
  | coded tree width ss =>
    simpa only [ByteArray.size_empty,Nat.zero_add,count] using
      drain_size (ss := ss) (out := .empty) h eq

theorem Pending.split (fits : n ≤ p.count) :
    p.drain = (p.take n).bind fun (b,r) => r.drain.map (b ++ ·) := by
  cases p with
  | plain tag src data =>
    change n ≤ data.size at fits
    simp [drain,take,ByteArray.extract_append_extract,Nat.max_eq_right fits]
  | coded tree width ss =>
    rw [drain,Zstd.Sequence.drain_request ss n fits,take]
    cases copy .empty n ss <;> rfl

theorem Pending.residual (fits : n ≤ p.count) (ok : p.take n = some (buf,rest)) :
    n + rest.count = p.count := by
  cases p with
  | plain tag src data =>
    change n ≤ data.size at fits
    simp [take] at ok
    rw [← ok.2]
    simp [count]
    omega
  | coded tree width ss =>
    simp only [take,Option.map_eq_some_iff] at ok
    obtain ⟨⟨_,_⟩,step,eq⟩ := ok
    cases eq
    exact copy_remaining step

theorem Pending.Valid.step (h : p.Valid) (fits : n ≤ p.count) (full : p.drain = some data)
    (ok : p.take n = some (buf,rest)) : buf.size = n ∧ rest.Valid := by
  cases p with
  | plain tag src bytes =>
    change n ≤ bytes.size at fits
    simp [take] at ok
    rw [← ok.1,← ok.2]
    simp [Valid,Nat.min_eq_left fits]
  | coded tree width ss =>
    obtain ⟨b,q,_,eq,s,v,_⟩ := Zstd.Sequence.cursor_split (ss := ss) h fits full
    rw [take,eq,Option.map_some] at ok
    cases ok
    exact ⟨s,v⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
