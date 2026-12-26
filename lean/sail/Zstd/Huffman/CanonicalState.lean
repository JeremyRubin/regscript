import Zstd.Huffman.CanonicalCode
import Zstd.Huffman.HistogramState

/-! The address of a symbol is its rank offset plus the space used
    by earlier symbols of the same rank. This is the index used by
    the canonical rank-write theorem. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Canonical

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def rankStart (ws : List Nat) (w : Nat) :=
  ((List.range' 1 (w-1)).map fun v => ws.count v <<< (v-1)).sum

def cursor (ws done : List Nat) (w : Nat) :=
  rankStart ws w + (done.count w <<< (w-1))

def packed (log i w : Nat) := i * 256+(log+1-w)

def cell (v : Registers) (j : Nat) := v 20+2*j

structure Input (domain : Nat → Prop) (v : Registers) (m : RAM) (ws : List Nat) (log : Nat) : Prop where
  length : v 11+1 = ws.length
  small : ws.length ≤ 256
  even : v 15 = 0
  depth : v 17 = log
  lo : 0 < log
  hi : log ≤ 11
  bounded : ∀ w, w ∈ ws → w ≤ log
  complete : rankStart ws (log+1) = 2^log
  top : v 2+520 < 2^64
  weights : Mapped domain ws.length (v 2+212)
  data : ∀ i w, ws[i]? = some w → (m (v 2+212 + i)).toNat = w
  slots : Mapped domain 48 (v 2+472)
  counts : ∀ w, 0 < w → w ≤ log → readLE m 4 (Histogram.slot v w) = ws.count w
  apart : v 2+520 ≤ v 20
  endPtr : cell v (2^log) ≤ 2^64
  table : Mapped domain (2*2^log) (v 20)

def Keep (v r : Registers) :=
  ∀ j, j ∉ [5,6,7,11,15,16,17,28,29,30,31] → r j = v j

def Outside (v : Registers) (log p : Nat) :=
  p < v 2+476 ∨ v 2+476+4*log ≤ p

def Stable (v : Registers) (m a : RAM) (log : Nat) :=
  ∀ p, Outside v log p → (p < v 20 ∨ cell v (2^log) ≤ p) → a p = m p

def Written (v : Registers) (a : RAM) (ws done : List Nat) (log : Nat) :=
  ∀ before w after, done = before ++ w::after → 0 < w →
    ∀ j, j < 2^(w-1) →
      readLE a 2 (cell v (cursor ws before w+j)) = packed log before.length w

structure Symbol (v r : Registers) (ws : List Nat) (log i : Nat) : Prop where
  keep : Keep v r
  count : r 5 = ws.length
  table : r 6 = v 2+472
  depth : r 11 = log+1
  index : r 15 = i
  weights : r 16 = v 2+212
  one : r 17 = 1

structure Progress (v : Registers) (m a : RAM) (ws done : List Nat) (log : Nat) : Prop where
  stable : Stable v m a log
  ranks : ∀ w, 0 < w → w ≤ log → readLE a 4 (Histogram.slot v w) = cursor ws done w
  written : Written v a ws done log

variable {domain : Nat → Prop} {v : Registers} {m : RAM} {ws done rest : List Nat}
  {log w : Nat}

theorem rankStart.next (ws : List Nat) (n : Nat) :
    rankStart ws (n+2) = rankStart ws (n+1) + (ws.count (n+1) <<< n) := by
  unfold rankStart
  rw [show n+2-1 = n+1 by omega,Nat.add_sub_cancel,List.range'_1_concat]
  simp [Nat.add_comm 1]

theorem rankStart.mono (ws : List Nat) {i j : Nat} (lo : 0 < i) (le : i ≤ j) :
    rankStart ws i ≤ rankStart ws j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases endPt : i = j+1
    · rw [endPt]; exact Nat.le_refl _
    have prev := ih (by omega)
    cases j with
    | zero => omega
    | succ j =>
      rw [rankStart.next]
      exact Nat.le_trans prev (Nat.le_add_right ..)

theorem Input.cap (h : Input domain v m ws log) : 2^log ≤ 2048 :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h.hi

theorem Input.rankBound (h : Input domain v m ws log) (pos : 0 < w) (small : w ≤ log+1) :
    rankStart ws w ≤ 2^log :=
  Nat.le_trans (rankStart.mono ws pos small) (Nat.le_of_eq h.complete)

theorem Input.address (h : Input domain v m ws log) (small : w ≤ log) :
    Histogram.slot v w < 2^64 ∧ Mapped domain 4 (Histogram.slot v w) := by
  have := h.top
  have := h.hi
  unfold Histogram.slot
  exact ⟨by omega,fun p lo hi => h.slots p (by omega) (by omega)⟩

theorem Input.present (h : Input domain v m ws log) (part : ws = done ++ w::rest) : w ≤ log :=
  h.bounded w (by rw [part]; simp)

theorem cursor.next (ws done : List Nat) (w : Nat) :
    cursor ws (done ++ [w]) w = cursor ws done w+2^(w-1) := by
  simp [cursor,List.count_append,Nat.shiftLeft_eq,Nat.add_mul,Nat.add_assoc]

theorem cursor.bound (part : ws = done ++ w::rest) (pos : 0 < w) :
    cursor ws done w+2^(w-1) ≤ rankStart ws (w+1) := by
  cases w with
  | zero => omega
  | succ n =>
    rw [rankStart.next,cursor,Nat.add_sub_cancel,Nat.add_assoc,Nat.add_le_add_iff_left,
      Nat.shiftLeft_eq,Nat.shiftLeft_eq,← Nat.succ_mul]
    apply Nat.mul_le_mul_right
    rw [part,List.count_append,List.count_cons_self]
    omega

theorem Input.room (h : Input domain v m ws log) (part : ws = done ++ w::rest) (pos : 0 < w) :
    cursor ws done w+2^(w-1) ≤ 2^log :=
  Nat.le_trans (cursor.bound part pos) (h.rankBound (by omega) (Nat.succ_le_succ (h.present part)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Canonical
