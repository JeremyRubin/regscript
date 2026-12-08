import RegScript.Execute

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

end RegScript.VM.CTimelock
