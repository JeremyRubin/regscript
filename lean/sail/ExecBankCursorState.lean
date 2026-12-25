import ExecBankCursorMath

/-! Separation and result contracts shared by standalone bank operations
  and cursor reads that appear in a batch argument. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start pc fuel pool bank age pos id count prev selector n table len value : Nat}

/-- In both callers the age and bank outputs are separate local
    variables between the cursor frame and the deque descriptors. -/
structure Space (domain : Nat → Prop) (sp pool bank age pos : Nat) : Prop where
  outputs : sp ≤ age ∧ age+8 ≤ bank ∧ bank+4 ≤ pool
  ageOut : Mapped domain 8 age
  bankOut : Mapped domain 4 bank
  room : pool+1847 ≤ 2^64
  mapped : Mapped domain 1847 pool
  fits : pos+4 ≤ 2^64
  word : Mapped domain 4 pos
  apart : pos+4 ≤ sp-64 ∨ pool+1847 ≤ pos

def position (table selector : Nat) := table + 4 * ((selector-1)/2)

/-- Preflight has resolved the bank byte and validated the selector.
    Execution checks the signed movement against the current count. -/
structure Input (domain : Nat → Prop) (v : Registers) (pc : Nat) (m : RAM)
    (selector n table len id prev count : Nat) : Prop where
  stack : Stack domain v pc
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

def Outside (v : Registers) (bank age i : Nat) :=
  (i < base v ∨ v 2 ≤ i) ∧ (i < bank ∨ bank+4 ≤ i) ∧ (i < age ∨ age+8 ≤ i)

def update (m : RAM) (pos : Nat) : Option Nat → RAM
  | none => m
  | some value => storeLE m 4 pos value

structure Bound (domain : Nat → Prop) (v : Registers) (pool bank age pos id : Nat)
    (m a : RAM) : Prop where
  space : Space domain (v 2) pool bank age pos
  small : id < 64
  output : readLE a 4 bank = id
  same : ∀ i, Outside v bank age i → a i = m i

theorem Bound.slot (data : Bound domain v pool bank age pos id m a) :
    readLE a 4 pos = readLE m 4 pos := by
  have := data.space.outputs
  have := data.space.apart
  exact read_same _ _ fun i lo hi => data.same i (by unfold Outside base; omega)

theorem Bound.row (data : Bound domain v pool bank age pos id m a) :
    readLE a 4 (pool+24 * id+12) = readLE m 4 (pool+24 * id+12) := by
  have := data.space.outputs
  exact read_same _ _ fun i lo hi => data.same i (by unfold Outside; omega)

theorem Bound.keep (data : Bound domain v pool bank age pos id m a)
    (same : ∀ i, i < base v ∨ v 2 ≤ i → z i = a i) :
    Bound domain v pool bank age pos id m z := by
  have := data.space.outputs
  exact ⟨data.space, data.small,
    (read_same _ _ (fun i lo hi => same i (by omega))).trans data.output,
    fun i away => (same i away.1).trans (data.same i away)⟩

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc bank age pos id : Nat) (m : RAM) (answer : Option Nat) :=
  ∃ a, PolicyOp.Answer text domain s v pc a answer.isSome ∧
    readLE a 4 bank = id ∧
    (∀ i, Outside v bank age i → a i = update m pos answer i) ∧
    (∀ value, answer = some value → readLE a 8 age = value)

theorem Bound.abort (data : Bound domain v pool bank age pos id m a)
    (frame : Frame domain v w pc a)
    (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+66) w a) :
    Result text domain s v pc bank age pos id m none :=
  ⟨a, frame.abort code.layout image hit, data.output, data.same, fun _ h => by contradiction⟩

theorem Result.before {ans : Option Nat} (result : Result text domain s w pc bank age pos id m ans)
    (held : Preserved v w) : Result text domain s v pc bank age pos id m ans := by
  obtain ⟨a, ⟨k, u, saved, status, hit⟩, out, same, read⟩ := result
  refine ⟨a, ⟨k, u, held.trans saved, status, hit⟩, out, ?_, read⟩
  unfold Outside base at *
  rwa [held 2 rfl] at same

theorem copied (m : RAM) (dst src : Nat) :
    readLE (Link.moveBytes m dst src 4) 4 dst = readLE m 4 src := by
  simp only [readLE, Link.moveBytes]
  repeat rw [if_pos (by omega)]
  simp [Nat.add_assoc]

theorem sent (m a : RAM) (dst src i value : Nat)
    (live : dst ≤ i ∧ i < dst+4) :
    Link.moveBytes (storeLE a 4 src value) dst src 4 i = storeLE m 4 dst value i := by
  rw [Link.moveBytes, if_pos live]
  have : i = dst ∨ i = dst+1 ∨ i = dst+2 ∨ i = dst+3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [storeLE]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
