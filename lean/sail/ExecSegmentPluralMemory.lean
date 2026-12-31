import ExecSegmentPluralCode
import SourceBankMemory
import ExecSegmentSingle

/-! Each emission updates the local count and a segment descriptor
  after shortening bank zero. Neither overwrites a borrowed payload or its length. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {route : Route} {ret : Nat} {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
  {v w t u : Registers} {m a z : RAM} {text : List Nat}
  {start pc fuel p pool lengths arena i n k f j first : Nat}
  {b : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {sel : UInt8} {xs : Bytes} {values : List Bytes}

def PluralWrites (v : Registers) (pool n k : Nat) (a m : RAM) :=
  ∀ r, (r < v 12+16*n ∨ v 12+16*(n+k) ≤ r) →
    (r < pool+12 ∨ pool+16 ≤ r) → (r < bottom v ∨ v 2 ≤ r) → a r = m r

def Descriptors (domain : Nat → Prop) (m : RAM) (ptr : Nat) (values : List Bytes)
    (valid : Nat → Nat → Prop) :=
  ∀ j bs, values[j]? = some bs →
    ∃ p, readLE m 8 (ptr+16*j) = p ∧ readLE m 8 (ptr+16*j+8) = bs.length ∧
      SourceOp.Borrow domain m p bs ∧ bs.length ≤ 520 ∧ valid p bs.length

def PluralRejected (route : Route) (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v : Registers) (pc ret start i n : Nat) (m : RAM) :=
  ∃ fuel w, Nested route domain v w pc ret m i n ∧ Link.AtPC text domain s fuel (start+65) w m

structure FirstRow (domain : Nat → Prop) (v : Registers) (m : RAM)
    (pool lengths arena : Nat) (bank : ReleaseMachine.Bank) (b : ReleaseDirectory.Bank)
    (first : Nat) (valid : Nat → Nat → Prop) : Prop where
  data : SourceOp.Row domain m pool arena b first bank.values.length
  values : ∀ {a : RAM}, PluralWrites v pool 0 64 a m → ∀ f xs, bank.values[f]? = some xs →
    let j := Deque.index first f b.capacity
    let p := SourceOp.slotPtr arena b j
    SourceOp.Stored domain a (v 10) (v 12) lengths j p b xs ∧ xs.length ≤ 520 ∧
      valid (SourceOp.payloadPtr b lengths p) xs.length

structure PluralInput (domain : Nat → Prop) (v : Registers) (m : RAM)
    (pool lengths arena : Nat) (banks : List ReleaseMachine.Bank)
    (valid : Nat → Nat → Prop) : Prop where
  view : SourceOp.Banks domain m v pool lengths arena banks
  nonzero : pool ≠ 0
  machine : Mapped domain 352 (v 10)
  room : v 10+352 ≤ 2^64
  above : v 2 ≤ v 12
  before : v 12+1032 ≤ pool
  mapped : Mapped domain 1024 (v 12)
  head : ∀ bank, banks[0]? = some bank →
    ∃ b first, FirstRow domain v m pool lengths arena bank b first valid

theorem PluralInput.space (input : PluralInput domain v m pool lengths arena banks valid) :
    v 12+1032 < 2^64 := by
  have := input.view.room
  have := input.before
  omega

theorem PluralInput.readAgain (input : PluralInput domain v m pool lengths arena banks valid)
    (writes : PluralWrites v pool 0 64 a m) {q size : Nat} (lo : pool+16 ≤ q) :
    readLE a size q = readLE m size q := by
  have := input.before
  have := input.above
  exact read_same _ _ (fun r l h => writes r (by omega) (by omega) (by omega))

theorem Nested.pluralPut (live : Nested route domain v w pc ret m i n)
    (r x : Nat) (ok : volatile r = true) :
    Nested route domain v (put w r x) pc ret m i n :=
  live.keep (.put_reg _ _ _ ok) (fun _ _ _ => rfl)

structure Cursor (route : Route) (domain : Nat → Prop) (v w : Registers) (pc ret : Nat) (a : RAM)
    (i n pool lengths : Nat) (b : ReleaseDirectory.Bank) (front f j : Nat) (pending : Bool) :
    Prop extends Nested route domain v w pc ret a i (j+pending.toNat) where
  row : w 10 = pool
  left : w 11 = n-j
  parts : w 12 = v 12
  ptr : w 13 = route.form.base v+route.form.delta
  offset : w 14 = b.offset
  capacity : w 15 = b.capacity
  stride : w 16 = b.stride
  table : w 17 = lengths
  pos : w 5 = front+f
  wordStride : w 6 = b.stride
  index : pending = true → w 7 = j

theorem Cursor.temp (c : Cursor route domain v w pc ret a i n pool lengths b first f j true)
    (r x : Nat) (ok : r = 28 ∨ r = 29 ∨ r = 30) :
    Cursor route domain v (put w r x) pc ret a i n pool lengths b first f j true := by
  rcases ok with rfl | rfl | rfl <;>
    exact ⟨c.toNested.pluralPut _ _ rfl, c.row, c.left, c.parts, c.ptr, c.offset, c.capacity,
      c.stride, c.table, c.pos, c.wordStride, c.index⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
