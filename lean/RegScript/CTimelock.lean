import RegScript.CPolicyEncode

namespace RegScript.VM.CTimelock

inductive Mode where
  | height | time | blocks | intervals

def Mode.op : Mode → UInt8
  | .height => 0x11
  | .time => 0x1c
  | .blocks => 0x12
  | .intervals => 0x1d

@[export regscript_timelock_allowed]
def allowed (op : UInt8) (version lockTime seq : UInt32) (amount : UInt64) : Bool :=
  if op == 0x11 then seq != 0xffffffff && amount ≤ lockTime.toUInt64 && lockTime < 500000000
  else if op == 0x1c then seq != 0xffffffff && 500000000 ≤ amount && amount ≤ lockTime.toUInt64
  else version ≥ 2 && seq < 0x80000000 && ((seq / 4194304) % 2 == 1) == (op == 0x1d) &&
    amount ≤ (seq % 65536).toUInt64

private theorem criteria (m : Mode) (ctx : Context) (version : UInt32) (amount : UInt64)
    (ver : (ctx.version % (2^32)).toNat = version.toNat)
    (v : Bytes) (decoded : PolicyNumber.timelockAmount v = some amount.toNat) :
    timelock ctx m.op v =
      guard (allowed m.op version ctx.lockTime ctx.sequence amount) := by
  cases m <;>
    simp [Mode.op, timelock, decoded, allowed, UInt32.lt_iff_toNat_lt,
      UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le, ← UInt32.toNat_inj,
      Nat.testBit_eq_decide_div_mod_eq, guard, Bool.and_assoc] <;>
    split <;> simp_all [failure, Alternative.failure] <;> grind

theorem step (m : Mode) (ctx : Context) (frame : ExecFrame) (off : Nat)
    (sel : UInt8) (st : Machine) (version : UInt32) (amount : UInt64) (bytes : Bytes)
    (ver : (ctx.version % (2^32)).toNat = version.toNat)
    (source : st.source frame.ordinals.head? sel = some bytes)
    (decoded : PolicyNumber.timelockAmount bytes = some amount.toNat) :
    policy ctx frame off 0 [m.op, sel] st =
      if allowed m.op version ctx.lockTime ctx.sequence amount then some st else none := by
  have eq := criteria m ctx version amount ver bytes decoded
  cases h : allowed m.op version ctx.lockTime ctx.sequence amount <;>
    cases m <;> simp only [Mode.op] at eq h ⊢ <;>
    simp [policy, source, eq, h, guard, failure, Alternative.failure]

open CPolicyWord CPolicyEncode CPolicyArithmetic PolicyNumber

/-- Read, then canonically re-encode an unsigned lock argument. -/
def amountBits (bs : Bytes) : Option UInt64 := do
  guard (bs.length ≤ 5)
  let w ← decodeBits bs
  guard (!negative w && encodeBits w == bs)
  return w

private theorem short_int64 (bs : Bytes) (len : bs.length ≤ 5) :
    int64 bs = some (decode bs) := by
  have width : bs.length ≤ 9 := by omega
  have bound : -(2^63) ≤ decode bs ∧ decode bs < 2^63 := by
    cases rev : bs.reverse with
    | nil => simp [decode, rev]
    | cons top rest =>
      let digits := top % 128 :: rest
      have n : digits.length ≤ 5 := by
        have eq := congrArg List.length rev
        simp only [List.length_reverse, List.length_cons] at eq
        change rest.length + 1 ≤ 5
        omega
      have small : unsigned digits < 256^5 := Nat.lt_of_lt_of_le (unsigned_lt _)
        (Nat.pow_le_pow_right (by decide) n)
      have mag : rest.foldl (fun v b => v * 256 + b.toNat) (top.toNat % 128) = unsigned digits := by
        change _ = rest.foldl _ (0 * 256 + (top % 128).toNat)
        simp [UInt8.toNat_mod]
      simp only [decode, rev, mag, Int.ofNat_eq_natCast]
      split <;> omega
  simp [int64, width, guard, failure, Alternative.failure]
  split <;> simp_all <;> omega

theorem amount_eq (bs : Bytes) : timelockAmount bs = (amountBits bs).map UInt64.toNat := by
  by_cases len : bs.length ≤ 5
  · have eq := short_int64 bs len
    rw [decode_eq] at eq
    cases dec : decodeBits bs with
    | none => simp [dec] at eq
    | some w =>
      have decoded : decode bs = signed w := by simpa [dec] using eq.symm
      have wlt := w.toNat_lt
      by_cases h : w.toNat < 2 ^ 63
      · have val : signed w = (w.toNat : Int) := if_pos h
        have pos : negative w = false := by simp [negative, UInt64.le_iff_toNat_le]; omega
        have enc : encode (w.toNat : Int) = encodeBits w := val ▸ encode_signed w
        simp [amountBits, timelockAmount, len, dec, decoded, enc, val, pos, guard,
          failure, Alternative.failure]
        split <;> rfl
      · have val : signed w < 0 := by simp [signed, h]; omega
        have neg : negative w = true := by simp [negative, UInt64.le_iff_toNat_le]; omega
        simp [amountBits, timelockAmount, len, dec, decoded, neg, guard, show ¬0 ≤ signed w by omega,
          failure, Alternative.failure]
  · simp [amountBits, timelockAmount, len, guard, failure, Alternative.failure]

theorem raw_step (m : Mode) (ctx : Context) (frame : ExecFrame) (off : Nat)
    (sel : UInt8) (st : Machine) (version : UInt32)
    (ver : (ctx.version % (2^32)).toNat = version.toNat) :
    policy ctx frame off 0 [m.op, sel] st = (do
      let bytes ← st.source frame.ordinals.head? sel
      let w ← amountBits bytes
      guard (allowed m.op version ctx.lockTime ctx.sequence w)
      return st) := by
  cases src : st.source frame.ordinals.head? sel with
  | none => cases m <;> simp [policy, Mode.op, src]
  | some bs =>
    cases dec : amountBits bs with
    | none =>
      have invalid := amount_eq bs
      rw [dec] at invalid
      cases m <;> simp [policy, timelock, Mode.op, src, dec, invalid]
    | some w =>
      rw [step m ctx frame off sel st version w bs ver src (by simp [amount_eq, dec])]
      simp [dec, guard, failure, Alternative.failure]
      split <;> rfl

theorem raw_exec (m : Mode) (ctx : Context) (frame : ExecFrame) (off : Nat)
    (sel : UInt8) (st : Machine) (version : UInt32)
    (ver : (ctx.version % (2^32)).toNat = version.toNat) :
    execInstr ctx frame (.op off 0xb0 [m.op, sel]) st = (do
      let paid ← st.debit 1
      let bytes ← paid.source frame.ordinals.head? sel
      let w ← amountBits bytes
      guard (allowed m.op version ctx.lockTime ctx.sequence w)
      return paid) := by
  cases paid : st.debit 1 <;> simp [execInstr, paid, raw_step m ctx frame off sel _ version ver]

end RegScript.VM.CTimelock
