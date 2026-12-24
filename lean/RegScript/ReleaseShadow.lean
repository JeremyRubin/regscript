import RegScript.ReleaseInterpreter

namespace RegScript.ReleaseCalls
open ReleaseMachine

/-- Value-level model of the two register arrays in memory.c. The shadow
can contain arbitrary bytes on entry. A dirty bit makes its slot live. -/
structure Shadow where
  base : Register → Bytes
  temp : Register → Bytes
  dirty : Nat

def Shadow.read (s : Shadow) (r : Register) :=
  if s.dirty.testBit r.val then s.temp r else s.base r

private def store (file : Register → Bytes) (dst : Register) (value : Bytes) :=
  fun r : Register => if r = dst then value else file r

def Shadow.write (mask : Nat) (s : Shadow) (dst : Register) (value : Bytes) : Shadow :=
  if (0x7fff ^^^ mask).testBit dst.val then
    {s with temp := store s.temp dst value, dirty := s.dirty ||| (1 <<< dst.val)}
  else
    {s with base := store s.base dst value}

/-- On every write, the callee sees the newest value. The base register
file simultaneously holds the values that must survive the return. -/
def Shadow.Matches (s : Shadow) (mask : Nat) (saved live : State) : Prop :=
  ∀ r : Register, s.read r = live.registers r ∧
    (mask.testBit r.val = true → s.dirty.testBit r.val = false) ∧
    s.base r = if mask.testBit r.val then live.registers r else saved.registers r

theorem shadow_start (mask : Nat) (saved : State) (temp : Register → Bytes) :
    (Shadow.mk saved.registers temp 0).Matches mask saved saved := by
  intro r
  simp [Shadow.read]

/-- Argument loading and nested CLOBBER calls use this same update. -/
theorem shadow_write {mask : Nat} {s : Shadow} {saved live : State}
    (ok : s.Matches mask saved live) (dst : Register) (value : Bytes) :
    (s.write mask dst value).Matches mask saved
      {live with registers := store live.registers dst value} := by
  intro r
  have bit : (0x7fff ^^^ mask).testBit dst.val = !mask.testBit dst.val := by
    rw [Nat.testBit_xor, show (0x7fff : Nat) = 2^15 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    simp [dst.isLt]
  specialize ok r
  by_cases same : r = dst
  · subst r
    cases h : mask.testBit dst.val
    · simp [Shadow.write, bit, h, store, Shadow.read, Nat.testBit_or,
        Nat.shiftLeft_eq, show s.base dst = saved.registers dst by simpa [h] using ok.2.2]
    · simp [Shadow.write, bit, h, store, Shadow.read, ok.2.1 h]
  · have diff : dst.val ≠ r.val := fun e => same (Fin.ext e.symm)
    unfold Shadow.read at ok
    cases h : mask.testBit dst.val <;>
      simpa [Shadow.write, bit, h, Shadow.read, Nat.testBit_or, Nat.shiftLeft_eq,
        Nat.testBit_two_pow, diff, store, same] using ok

theorem shadow_return (host : Host) {mask : Nat} {s : Shadow} {saved live : State}
    (ok : s.Matches mask saved live) :
    {live with registers := s.base} = (ReleaseInterpreter.effects host).restore mask saved live := by
  have eq := funext fun r => (ok r).2.2
  rw [eq]
  rfl

end RegScript.ReleaseCalls
