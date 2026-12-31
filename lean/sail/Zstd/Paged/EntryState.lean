import Zstd.Paged.EntryCode

/-! Shared ABI of the two public P2 entry points. Only a successful
    planner guard requires space for the page lifetime table. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

inductive Mode
  | visit | plan
  deriving DecidableEq

def Mode.start : Mode → Nat | .visit => ZstdPC.paged | .plan => ZstdPC.plan
def Mode.size : Mode → Nat | .visit => 256 | .plan => 240
def Mode.offset : Mode → Nat | .visit => 8 | .plan => 0
def Mode.slots : Mode → List (Nat × Nat) | .visit => visitSlots | .plan => planSlots
def Mode.ret : Mode → Nat | .visit => ZstdPC.paged+40 | .plan => ZstdPC.plan+43
def Mode.stack (mode : Mode) (v : Registers) := v 2-mode.size
def Mode.output (mode : Mode) (v : Registers) := mode.stack v+mode.offset

def Capacity (n : Nat) := 131072 < n ∧ n ≤ 4000000

def Mode.Admit (mode : Mode) (v : Registers) :=
  Capacity (v 14) ∧ (mode = .plan → v 15 ≠ 0)

def pages (n : Nat) := (n+2047)/2048

structure Table (domain : Nat → Prop) (v : Registers) : Prop where
  above : v 2 ≤ v 15
  room : v 15+2*pages (v 14) < 2^64
  mapped : Mapped domain (2*pages (v 14)) (v 15)

structure Entry (domain : Nat → Prop) (mode : Mode) (v : Registers) : Prop where
  fits : ∀ i, v i < 2^64
  space : mode.size ≤ v 2
  mapped : Mapped domain mode.size (mode.stack v)

def Mode.saved (mode : Mode) (v : Registers) (m : RAM) :=
  applyStores (Spill.saves v (mode.stack v) mode.slots) m

structure Descriptor (mode : Mode) (v : Registers) (p : Nat) (a : RAM) : Prop where
  base : readLE a 8 p = v 13
  position : readLE a 4 (p+8) = 0
  size : readLE a 4 (p+12) = v 14
  clear : ∀ i, p+16 ≤ i → i < p+160 → a i = 0
  visit : readLE a 8 (p+160) = if mode = .visit then v 15 else 0
  arg : readLE a 8 (p+168) = if mode = .visit then v 16 else 0
  last : readLE a 8 (p+176) = if mode = .plan then v 15 else 0

structure Arguments (mode : Mode) (v w : Registers) : Prop where
  link : w 1 = address mode.ret
  sp : w 2 = mode.stack v
  work : w 10 = v 10
  body : w 11 = v 11
  len : w 12 = v 12
  out : w 13 = mode.output v
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ mode.slots.map Prod.fst → w i = v i

structure Call (domain : Nat → Prop) (mode : Mode) (v : Registers) (m : RAM)
    (w : Registers) (a : RAM) : Prop extends Arguments mode v w where
  valid : mode.Admit v
  mapped : Mapped domain 184 (w 13)
  bound : w 13+184 ≤ v 2
  fields : Descriptor mode v (w 13) a
  table : mode = .plan → Table domain v
  indices : mode = .plan → ∀ i, i < pages (v 14) → readLE a 2 (v 15+2 * i) = i
  saved : ∀ i, w 13+184 ≤ i → i < v 2 → a i = mode.saved v m i
  outside : ∀ i, (i < w 2 ∨ v 2 ≤ i) →
    (mode = .plan → i < v 15 ∨ v 15+2*pages (v 14) ≤ i) → a i = m i

variable {domain : Nat → Prop} {mode : Mode} {v : Registers} {m : RAM}

theorem Entry.top (h : Entry domain mode v) : mode.stack v+mode.size = v 2 :=
  Nat.sub_add_cancel h.space

theorem Mode.inside (mode : Mode) :
    ∀ x ∈ mode.slots, mode.offset+184 ≤ x.2 ∧ x.2+8 ≤ mode.size := by
  cases mode <;> decide

theorem Mode.savedOutside {i : Nat} (h : Entry domain mode v)
    (away : i < mode.stack v ∨ v 2 ≤ i) : mode.saved v m i = m i := by
  apply Spill.untouched_byte
  intro x mem
  have := h.top
  have := (mode.inside x mem).2
  omega

theorem Entry.record (h : Entry domain mode v) :
    Mapped domain 184 (mode.output v) ∧ mode.output v+184 ≤ v 2 := by
  have := h.top
  have size : mode.offset + 184 ≤ mode.size := by cases mode <;> decide
  unfold Mode.output
  exact ⟨fun i lo hi => h.mapped i (by omega) (by omega), by omega⟩

theorem Capacity.count {n : Nat} (h : Capacity n) : 0 < pages n ∧ pages n ≤ 1954 := by
  unfold Capacity at h
  unfold pages
  omega

theorem capTest {n : Nat} (fit : n < 2^64) :
    biased rv (rv.plus n 0) ≥ threshold rv ↔ Capacity n := by
  rw [show rv.plus n 0 = n from Nat.mod_eq_of_lt fit, biased,
    show rv.plus (sx 32 (0xffc2f*4096)) 0x6ff = 2^64-4000001 by decide,
    show threshold rv = 2^64-3868928 by decide]
  change (n+(2^64-4000001)) % 2^64 ≥ 2^64-3868928 ↔ _
  unfold Capacity
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
