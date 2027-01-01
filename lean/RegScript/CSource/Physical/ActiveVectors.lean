import RegScript.CSource.Physical.Forward
import RegScript.CSource.Physical.Lowering
import RegScript.Extensions.Instructions

namespace RegScript.CSource.Physical.ActiveVectors
open VM Extensions
open ReleaseMachine (Op)
open StreamingSha (Fields Mode)

variable {ctx : Invocation}

/-- Packed counts in stream_fields are read from the high three bits.
The two escape forms select a longer header before any vector is read. -/
def readFields (wire : Bytes) : Option Fields := do
  let a := (← wire[0]?).toNat
  let width := (a &&& 31) + 1
  let count := a >>> 5
  if count ≠ 0 then return ⟨.finalize,width,0x20,false,count,1⟩
  let b := (← wire[1]?).toNat
  guard (b ≤ 0xc7)
  let framed := decide (128 ≤ b)
  if b = 0 ∨ (8 ≤ b ∧ b ≤ 0xc0) then return ⟨.finalize,width,0x20,framed,b &&& 127,2⟩
  let flag ← wire[2]?
  guard (flag ≠ 0xa0 ∧ (flag < 128 → width = 1))
  let mode := if flag < 128 then Mode.update else Mode.finalize
  let state := flag &&& 0x7f
  let n := (b &&& 7) - 1
  if n ≠ 6 then return ⟨mode,width,state,framed,n,3⟩
  let ext := (← wire[3]?).toNat
  guard (6 ≤ ext)
  return ⟨mode,width,state,framed,ext,4⟩

private theorem flags (a : Nat) (small : a < 32) (flag : UInt8) :
    (flag ≠ 0xa0 ∧ (flag < 128 → a % 32 + 1 = 1)) ↔
      (if flag < 128 then a = 0 else flag &&& 0x7f ≠ 0x20) := by
  simp only [ne_eq,← UInt8.toNat_inj,UInt8.toNat_and,
    show (0x7f : UInt8).toNat = 127 by rfl,
    show (0x20 : UInt8).toNat = 32 by rfl,
    show (0xa0 : UInt8).toNat = 160 by rfl,
    show flag.toNat &&& 127 = flag.toNat % 128 from Nat.and_two_pow_sub_one_eq_mod _ 7]
  have := flag.toNat_lt
  by_cases low : flag < 128
  · have smallFlag : flag.toNat < 128 := UInt8.lt_iff_toNat_lt.mp low
    simp only [low,true_implies,↓reduceIte]
    omega
  · have high : 128 ≤ flag.toNat := UInt8.le_iff_toNat_le.mp (UInt8.not_lt.mp low)
    simp only [low,false_implies,and_true,↓reduceIte]
    omega

theorem readFields_eq (wire : Bytes) : readFields wire = StreamingSha.readFields wire := by
  simp only [readFields,StreamingSha.readFields,Nat.shiftRight_eq_div_pow,
    show 2^5 = 32 by rfl,
    show ∀ x : Nat, x &&& 31 = x % 32 from fun x => Nat.and_two_pow_sub_one_eq_mod x 5,
    show ∀ x : Nat, x &&& 127 = x % 128 from fun x => Nat.and_two_pow_sub_one_eq_mod x 7,
    show ∀ x : Nat, x &&& 7 = x % 8 from fun x => Nat.and_two_pow_sub_one_eq_mod x 3]
  cases wire[0]? with
  | none => rfl
  | some x =>
    simp only [bind,Option.bind_some]
    by_cases full : 32 ≤ x.toNat
    · rw [if_pos full,if_pos (show x.toNat / 32 ≠ 0 by omega)]
    rw [if_neg full,if_neg (show ¬x.toNat / 32 ≠ 0 by omega)]
    cases wire[1]? with
    | none => rfl
    | some y =>
      simp only [Option.bind_some]
      by_cases short : y.toNat = 0 ∨ (8 ≤ y.toNat ∧ y.toNat ≤ 0xc0)
      · simp only [if_pos short,guard,if_pos (show y.toNat ≤ 0xc7 by omega)]
        rfl
      rw [if_neg short,if_neg short]
      by_cases ok : y.toNat ≤ 0xc7
      · simp only [guard,if_pos ok,pure,Option.bind_some]
        cases wire[2]? with
        | none => rfl
        | some z =>
          simp only [Option.bind_some,flags _ (Nat.lt_of_not_ge full) z]
          by_cases more : y.toNat % 8 < 7
          · simp only [if_pos more,if_pos (show y.toNat % 8 - 1 ≠ 6 by omega)]
          · simp only [if_neg more,if_neg (show ¬y.toNat % 8 - 1 ≠ 6 by omega)]
      · simp only [guard,if_neg ok]
        rfl

private def fields : Action ctx (do
    liftM (StreamingSha.readFields (← get).code)) where
  run m := (readFields m.code).map (·,m)
  correct m := by
    dsimp only
    rw [readFields_eq]
    change _ = (liftM (StreamingSha.readFields m.code) : Op Fields) (view m)
    cases StreamingSha.readFields m.code <;> rfl

private def parts (ord : Option Nat) (n : Nat) (framed : Bool) :
    Action ctx (StreamingSha.readParts ord n framed) := by
  unfold StreamingSha.readParts
  apply bindAction (segmentList ord n); intro xs
  apply bindAction (guardAction _); intro _
  exact pureAction _

private def single : Action ctx StreamingSha.singleCode where
  run m := some (StreamingSha.single m.code,m)
  correct _ := rfl

def join (dst : Nat) (ord : Option Nat) : Action ctx (StreamingSha.join dst ord) := by
  unfold StreamingSha.join
  apply bindAction single; intro direct
  split
  · apply bindAction codeByte; intro _
    simpa only [ReleaseWords.operand, ReleaseMachine.effects, bind_assoc] using
      (move (ctx := ctx) ord dst)
  apply bindAction codeByte; intro field
  apply bindAction (parts ord _ _); intro xs
  apply bindAction (guardAction _); intro _
  apply bindAction (debit _); intro _
  exact write _ _

/-- Decoding the state snapshots the source before the segment loop.
All grouped pops precede both the final charge and the destination write. -/
def stream (dst : Nat) (ord : Option Nat) : Action ctx (StreamingSha.stream dst ord) := by
  unfold StreamingSha.stream
  rw [← bind_assoc]
  apply bindAction fields; intro f
  apply bindAction (takeCode _); intro _
  dsimp only
  split
  · apply bindAction (pureAction _); intro s
    apply bindAction (parts ord _ _); intro xs
    apply bindAction (guardAction _); intro _
    apply bindAction (debit _); intro _
    apply bindAction (hashCount _ _); intro _
    exact write _ _
  · apply bindAction (source ord _); intro raw
    apply bindAction (liftAction _); intro s
    apply bindAction (parts ord _ _); intro xs
    apply bindAction (guardAction _); intro _
    apply bindAction (debit _); intro _
    apply bindAction (hashCount _ _); intro _
    exact write _ _

end RegScript.CSource.Physical.ActiveVectors
