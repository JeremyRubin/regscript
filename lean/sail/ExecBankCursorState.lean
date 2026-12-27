import ExecBankCursorMath

/-! Separation and result contracts shared by standalone bank operations
  and cursor reads that appear in a batch argument. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start pc fuel pool bank age pos id count prev selector n table len value : Nat}

/-- The helper publishes two separate results in the batch frame. -/
structure Space (domain : Nat → Prop) (sp pool bank age pos : Nat) : Prop where
  outputs : 0 < age ∧ sp ≤ age ∧ age+8 ≤ bank ∧ bank+4 ≤ pool
  ageOut : Mapped domain 8 age
  bankOut : Mapped domain 4 bank
  room : pool+1847 ≤ 2^64
  mapped : Mapped domain 1847 pool
  fits : pos+4 ≤ 2^64
  word : Mapped domain 4 pos
  apart : pos+4 ≤ sp ∨ pool+1847 ≤ pos

def position (table selector : Nat) := table + 4 * ((selector-1)/2)

/-- Preflight has resolved the bank byte and validated the selector.
    Execution checks the signed movement against the current count. -/
structure Input (domain : Nat → Prop) (v : Registers) (pc : Nat) (m : RAM)
    (selector n table len id prev count : Nat) : Prop where
  link : v 1 = address pc
  fits : address pc < 2^64
  space : Space domain (v 2) (v 10) (v 13) (v 14) (position table selector)
  sel : v 11 = rv.signed 32 selector
  arg : v 12 = rv.signed 32 n
  valid : selector ≠ 0 ∧ selector ≤ 2*len
  small : len ≤ 255
  number : n < 2^32
  cursorCount : readLE m 4 (v 10+1552) = len
  binding : readLE m 1 (v 10+(selector-1)/2+1592) = id
  bank : id < 64
  pointer : readLE m 8 (v 10+1568) = table
  previous : readLE m 4 (position table selector) = prev
  live : readLE m 4 (v 10+24 * id+12) = count

def Outside (bank age i : Nat) :=
  (i < bank ∨ bank+4 ≤ i) ∧ (i < age ∨ age+8 ≤ i)

def update (m : RAM) (pos : Nat) : Option Nat → RAM
  | none => m
  | some value => storeLE m 4 pos value

structure Bound (domain : Nat → Prop) (v : Registers) (pool bank age pos id : Nat)
    (m a : RAM) : Prop where
  space : Space domain (v 2) pool bank age pos
  small : id < 64
  output : readLE a 4 bank = id
  same : ∀ i, Outside bank age i → a i = m i

theorem Bound.slot (data : Bound domain v pool bank age pos id m a) :
    readLE a 4 pos = readLE m 4 pos := by
  have := data.space.outputs
  have := data.space.apart
  exact read_same _ _ fun i lo hi => data.same i (by unfold Outside; omega)

theorem Bound.row (data : Bound domain v pool bank age pos id m a) :
    readLE a 4 (pool+24 * id+12) = readLE m 4 (pool+24 * id+12) := by
  have := data.space.outputs
  exact read_same _ _ fun i lo hi => data.same i (by unfold Outside; omega)

theorem Bound.tablePtr (data : Bound domain v pool bank age pos id m a) :
    readLE a 8 (pool+1568) = readLE m 8 (pool+1568) := by
  have := data.space.outputs
  exact read_same _ _ fun i lo hi => data.same i (by unfold Outside; omega)

theorem pointer (index : w 16 = (selector-1)/2)
    (fits : position table selector + 4 ≤ 2^64) :
    rv.plus (rv.plus table (rv.left (w 16) 2)) 0 = position table selector := by
  rw [index]
  simp only [position, rv, add, slli, Nat.shiftLeft_eq] at *
  omega

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc bank age pos id : Nat) (m : RAM) (answer : Option Nat) :=
  ∃ a, PolicyOp.Answer text domain s v pc a answer.isSome ∧
    readLE a 4 bank = id ∧
    (∀ i, Outside bank age i → a i = update m pos answer i) ∧
    (∀ value, answer = some value → readLE a 8 age = value)

theorem Bound.abort (data : Bound domain v pool bank age pos id m a)
    (frame : Frame v w pc)
    (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+39) w a) :
    Result text domain s v pc bank age pos id m none := by
  obtain ⟨_, check⟩ := code.check
  have ret := check.failure w
  rw [frame.link, target_aligned frame.fits (by unfold address origin; omega), dispatch_zero] at ret
  exact ⟨a, ⟨_, _, (frame.put 10 0 (by decide)).kept, rfl, hit.then_tail image (by decide) ret⟩,
    data.output, data.same, fun _ h => by contradiction⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
