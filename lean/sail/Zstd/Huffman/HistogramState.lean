import Zstd.Huffman.HistogramCode
import RegScript.ZstdEntropy

/-! The sum is measured in code space, while a bin counts symbols.
    Invalid weights are rejected before accessing their bin. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Histogram

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def sum (ws : List Nat) := (ws.map Zstd.weightSize).sum

def valid (ws : List Nat) : Prop :=
  ws.all (· ≤ 11) ∧ 0 < sum ws ∧ sum ws < 2048

def slot (t : Registers) (x : Nat) := t 2+472+4*x

structure Input (domain : Nat → Prop) (t : Registers) (m : RAM) (ws : List Nat) : Prop where
  count : t 15 = ws.length
  positive : 0 < ws.length
  small : ws.length ≤ 255
  top : t 2+520 < 2^64
  weights : Mapped domain ws.length (t 2+212)
  bins : Mapped domain 48 (t 2+472)
  data : ∀ i x, ws[i]? = some x → (m (t 2+212 + i)).toNat = x
  enough : t 21 ≤ t 23
  endPtr : t 22+t 23 < 2^64
  work : t 20+5120 < 2^64

def Stable (t : Registers) (m a : RAM) : Prop :=
  ∀ p, p < t 2+472 ∨ t 2+520 ≤ p → a p = m p

structure Bins (t : Registers) (m a : RAM) (done : List Nat) : Prop where
  read : ∀ x, x ≤ 11 → readLE a 4 (slot t x) = done.count x
  outside : Stable t m a

def Keep (t r : Registers) : Prop :=
  ∀ j, j ∉ [5,6,7,12,16,17,20,21,23,28,29,30,31] → r j = t j

structure Base (t r : Registers) : Prop where
  keep : Keep t r
  work : r 20 = t 20+5120
  next : r 12 = t 22+t 21
  left : r 23 = t 23-t 21

structure State (t r : Registers) (done : List Nat) (leftCount : Nat) : Prop extends Base t r where
  limit : r 5 = 11
  one : r 6 = 1
  table : r 7 = t 2+472
  total : r 16 = sum done
  cursor : r 17 = t 2+212+done.length
  remaining : r 28 = leftCount
  bound : sum done ≤ done.length * 1024
  good : done.all (· ≤ 11)

open Classical in
def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start : Nat)
    (t : Registers) (m : RAM) (ws : List Nat) : Prop :=
  ∃ fuel r a, Base t r ∧ Stable t m a ∧
    if valid ws then Bins t m a ws ∧ r 16 = sum ws ∧
      Link.AtPC text domain s fuel (start+339) r a
    else Link.AtPC text domain s fuel (start+502) r a

variable {t : Registers} {m a : RAM} {done ws : List Nat} {x : Nat}

theorem Bins.add (h : Bins t m a done) (good : x ≤ 11) (small : done.length < 255) :
    Bins t m (storeLE a 4 (slot t x) (done.count x+1)) (done ++ [x]) := by
  constructor
  · intro y hy
    rw [List.count_append]
    by_cases same : x = y
    · subst y
      have : done.count x ≤ done.length := List.count_le_length
      rw [read_store _ _ _ _ (by omega)]
      simp
    have keep : readLE (storeLE a 4 (slot t x) (done.count x+1)) 4 (slot t y) =
        readLE a 4 (slot t y) := by
      apply read_same
      unfold slot
      exact fun p lo hi => store_outside _ _ _ _ _ (by omega)
    rw [keep,h.read y hy]
    simp [same]
  intro p away
  rw [store_outside _ _ _ _ _ (by unfold slot; omega)]
  exact h.outside p away

theorem sum.append (done : List Nat) (x : Nat) :
    sum (done ++ [x]) = sum done+Zstd.weightSize x := by
  simp [sum]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Histogram
