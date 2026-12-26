import Zstd.Huffman.HistogramState

/-! The last symbol fills the unused code space with a single power
    of two. Its own weight contributes to the rank-one check. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.LastWeight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def log (ws : List Nat) := (Histogram.sum ws).log2+1
def gap (ws : List Nat) := 2^log ws-Histogram.sum ws
def last (ws : List Nat) := (gap ws).log2+1
def full (ws : List Nat) := ws ++ [last ws]
def ones (ws : List Nat) := (full ws).count 1

def valid (ws : List Nat) : Prop :=
  gap ws = 2^(gap ws).log2 ∧ 2 ≤ ones ws ∧ ones ws%2 = 0

def logged (t : Registers) (a : RAM) (ws : List Nat) :=
  storeLE a 4 (t 10+8) (log ws)

def counted (t : Registers) (a : RAM) (ws : List Nat) :=
  storeLE (logged t a ws) 4 (Histogram.slot t (last ws)) (ws.count (last ws)+1)

def finished (t : Registers) (a : RAM) (ws : List Nat) :=
  storeLE (counted t a ws) 1 (t 2+212+ws.length) (last ws)

def Keep (r v : Registers) :=
  ∀ j, j ∉ [5,6,7,15,16,17] → v j = r j

def Stable (t : Registers) (a b : RAM) (ws : List Nat) :=
  ∀ p, (p < t 10+8 ∨ t 10+12 ≤ p) → (p < t 2+472 ∨ t 2+520 ≤ p) →
    p ≠ t 2+212+ws.length → b p = a p

structure Input (domain : Nat → Prop) (t r : Registers) (a : RAM) (ws : List Nat) : Prop where
  sp : r 2 = t 2
  frame : r 10 = t 10
  length : r 15 = ws.length
  small : ws.length ≤ 255
  top : t 2+520 < 2^64
  bins : Mapped domain 48 (t 2+472)
  read : ∀ x, x ≤ 11 → readLE a 4 (Histogram.slot t x) = ws.count x
  total : r 16 = Histogram.sum ws
  accepted : Histogram.valid ws
  frameTop : t 10+12 ≤ 2^64
  apart : t 2+520 ≤ t 10

structure Chosen (r v : Registers) (ws : List Nat) : Prop where
  keep : Keep r v
  count : v 15 = r 15
  depth : v 17 = log ws
  weight : v 5 = last ws
  two : v 16 = 2

structure Success (t v : Registers) (b : RAM) (ws : List Nat) : Prop where
  depth : v 17 = log ws
  weight : v 5 = last ws
  count : v 6 = ones ws
  weights : v 7 = t 2+212
  even : v 15 = 0
  two : v 16 = 2
  stored : readLE b 4 (t 10+8) = log ws
  bins : ∀ x, x ≤ 11 → readLE b 4 (Histogram.slot t x) = (full ws).count x
  finalByte : (b (t 2+212+ws.length)).toNat = last ws

open Classical in
def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start : Nat)
    (t r : Registers) (a : RAM) (ws : List Nat) : Prop :=
  ∃ fuel v b, Keep r v ∧ Stable t a b ws ∧
    if valid ws then Success t v b ws ∧ Link.AtPC text domain s fuel (start+597) v b
    else Link.AtPC text domain s fuel (start+502) v b

variable {domain : Nat → Prop} {t r u : Registers} {a : RAM} {ws : List Nat}

theorem Input.logBound (h : Input domain t r a ws) : log ws ≤ 11 :=
  (Nat.log2_lt (Nat.ne_of_gt h.accepted.2.1)).mpr h.accepted.2.2

theorem Input.powerBound (h : Input domain t r a ws) : 2^log ws ≤ 2048 :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h.logBound

theorem Input.strict (h : Input domain t r a ws) : Histogram.sum ws < 2^log ws :=
  (Nat.log2_lt (Nat.ne_of_gt h.accepted.2.1)).mp (Nat.lt_succ_self _)

theorem Input.space (h : Input domain t r a ws) : 0 < gap ws ∧ gap ws < 2048 := by
  have := h.powerBound
  have := h.strict
  have := h.accepted.2.1
  unfold gap
  omega

theorem Input.lastBound (h : Input domain t r a ws) : last ws ≤ 11 :=
  (Nat.log2_lt (Nat.ne_of_gt h.space.1)).mpr h.space.2

theorem Input.oneBound (h : Input domain t r a ws) : ones ws ≤ 256 := by
  have bound : ones ws ≤ (full ws).length := List.count_le_length
  have := h.small
  simp only [full,List.length_append,List.length_cons,List.length_nil] at bound
  omega

theorem Keep.trans {v : Registers} (ab : Keep r u) (bc : Keep u v) : Keep r v :=
  fun j free => (bc j free).trans (ab j free)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.LastWeight
