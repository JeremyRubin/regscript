import VerifierFetch
import Zstd.Build.RowState
import Zstd.Build.RowVerifier
import ZstdTableEntry

/-! Initialize the row cursor and the hoisted population-count masks.
    On each iteration the symbol selects a halfword on the local stack.
    The old halfword is the state and the incremented value goes back. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {domain : Nat → Prop} {s : Cpu} {w t u : Registers} {m : RAM}
  {freq : List Int} {log i x state fuel pc : Nat}

theorem Frame.rows (h : Frame domain w log freq) (fixed : Fixed w t log)
    (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+53) t m) :
    ∃ u, RowState w u log 0 ∧ Link.AtPC text domain s (fuel+15) (ZstdPC.buildFse+98) u m := by
  have limit := h.limit
  have dest := h.dest
  have stack := h.stackTop
  have top := h.top
  have ptr : rv.plus (t 10) 3 = w 10 + 3 := by
    rw [fixed.table]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨rowStart rv t,⟨?_,ptr,fixed.depth,?_,rfl,fixed.size,?_,rfl,rfl,rfl,rfl⟩,
    hit.then_tail verifier_image (by decide) (zstd_build_row.setup rv t)⟩
  · intro j q
    have free : j ∉ [5,6,7,10,12,13,15,16,17] := by
      simp [volatile] at q
      simp
      omega
    simp at free
    simp only [rowStart,put,free,↓reduceIte]
    exact fixed.kept j q
  · change rv.plus (t 2) 6 = _
    rw [fixed.stack]
    exact Nat.mod_eq_of_lt (by omega)
  · change rv.plus (rv.plus (t 10) 3) (rv.right (rv.left (t 14) 32) 30) = _
    rw [ptr,fixed.size]
    change add _ (slli _ _ >>> _) = _
    rw [add,slli,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
    omega

theorem RowState.transfer (r : RowState w t log i)
    (cursor : u 10 = w 10 + 4 * x + 3)
    (same : ∀ j, j ∉ [7,10,28,29] → u j = t j) : RowState w u log x := by
  refine ⟨?_,cursor,(same 11 (by decide)).trans r.depth,(same 12 (by decide)).trans r.next,
    (same 13 (by decide)).trans r.two,(same 14 (by decide)).trans r.size,
    (same 5 (by decide)).trans r.last,(same 6 (by decide)).trans r.scale,
    (same 15 (by decide)).trans r.pairs,(same 16 (by decide)).trans r.quads,
    (same 17 (by decide)).trans r.bytes⟩
  intro j q
  refine (same j ?_).trans (r.kept j q)
  simp [volatile] at q
  simp
  omega

theorem Frame.fetchRow (h : Frame domain w log freq) (r : RowState w t log i)
    (inside : i < 2^log) (symb : x < freq.length) (bound : state < 2 * 2^log)
    (symbol : readLE m 1 (sym w i) = x) (read : readLE m 2 (counters w + 2 * x) = state)
    (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+98) t m) :
    ∃ u, RowState w u log i ∧ u 7 = state ∧
      Link.AtPC text domain s (fuel+7) (if 2 ≤ state then ZstdPC.buildFse+68 else ZstdPC.buildFse+105) u
        (storeLE m 2 (counters w + 2 * x) (state+1)) := by
  have limit := h.limit
  have cap := h.valid.cap
  have dest := h.dest
  have stack := h.stackTop
  have top := h.top
  have tag : rv.plus (t 10) (2^64-1) = sym w i := by
    rw [r.cursor]
    change add _ _ = _
    unfold add sym
    omega
  have localPtr : rv.plus (rowIndex rv t x 28) 0 = counters w + 2 * x := by
    change add (add (t 12) (slli x 1)) 0 = _
    rw [r.next,add,add,slli,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    unfold counters
    omega
  have inc : rv.half (rv.plus state 1) = state+1 := by
    change add _ _ % 65536 = _
    unfold add
    omega
  let u := put (put (rowIndex rv t x) 7 state) 29 (rv.plus state 1)
  refine ⟨u,r.transfer r.cursor ?_,rfl,?_⟩
  · intro j free
    simp at free
    simp only [u,rowIndex,put,free,↓reduceIte]
  apply hit.then_segment verifier_image (by decide)
  change Link.Reaches domain (runSegment code rv 7 (ZstdPC.buildFse+98) t) m _
  rw [zstd_build_row.fetch,tag]
  refine Link.Reaches.load ?_ symbol ?_
  · intro j lo hi
    unfold sym at lo hi
    exact h.table j (by omega) (by omega)
  dsimp only
  rw [localPtr]
  refine Link.Reaches.load ?_ read ?_
  · intro j lo hi
    unfold counters at lo hi
    exact h.stack j (by omega) (by omega)
  refine Link.Reaches.store inc ?_
  rw [r.two]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Frame.ret (h : Frame domain w log freq) (kept : Preserved (put w 2 (sp w)) t)
    (link : w 1 = address pc) (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+107) t m) :
    ∃ u, Preserved w u ∧ Link.AtPC text domain s (fuel+2) pc u m := by
  have stack : rv.plus (t 2) 112 = w 2 := by
    rw [show t 2 = sp w from kept 2 rfl]
    exact (Nat.mod_eq_of_lt (by rw [h.stackTop]; exact h.top)).trans h.stackTop
  have step := zstd_build_row.ret rv t
  rw [Table.alignedLink hit ((kept 1 rfl).trans link),dispatch_zero,stack] at step
  refine ⟨_,?_,hit.then_tail verifier_image (by decide) step⟩
  intro j q
  by_cases eq : j = 2
  · subst j; rfl
  rw [put,if_neg eq,kept j q,put,if_neg eq]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
