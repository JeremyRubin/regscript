import RegScript.CPolicyEncode
import RegScript.CPolicyStack

namespace RegScript.VM.CPolicyWords
open PolicyNumber CPolicyArithmetic CPolicyWord CPolicyEncode

private theorem encoded (w : UInt64) : encodeWord (w.toNat : Int) = encodeBits w := encode_word w

/-- The whole decoded numeric handler, with its two symbolic byte operands
and every failed lookup, decode, or write, uses the checked word codecs. -/
theorem arithmetic_step (ctx : Context) (frame : ExecFrame) (offset dst : Nat)
    (kind a b : UInt8) (st : Machine) (op : kind = 4 ∨ kind = 5 ∨ kind = 6 ∨ kind = 7) :
    policy ctx frame offset dst [kind,a,b] st = (do
      let left ← st.source frame.ordinals.head? a
      let right ← st.source frame.ordinals.head? b
      let x ← decodeBits left
      let y ← decodeBits right
      st.write dst (encodeBits (lowWord kind x y))) := by
  rcases op with rfl | rfl | rfl | rfl <;>
    cases hx : st.source frame.ordinals.head? a <;> simp [policy, hx] <;>
    cases hy : st.source frame.ordinals.head? b <;> simp [decode_eq] <;>
    rename_i left right <;> cases dx : decodeBits left <;> simp <;>
    cases dy : decodeBits right <;>
    simp [add_eq, sub_eq, eq_eq, lt_eq, encoded]

theorem mul_step (ctx : Context) (frame : ExecFrame) (offset dst : Nat)
    (high a b : UInt8) (st : Machine) :
    policy ctx frame offset dst [0x20,high,a,b] st = (do
      let x ← decodeBits (← st.source frame.ordinals.head? a)
      let y ← decodeBits (← st.source frame.ordinals.head? b)
      let paid ← st.debit 1
      let mid ← paid.write high.toNat (encodeBits (highWord x y))
      mid.write dst (encodeBits (lowWord 0x20 x y))) := by
  cases hx : st.source frame.ordinals.head? a with
  | none => simp [policy, hx]
  | some left =>
    cases dx : decodeBits left with
    | none => simp [policy, hx, decode_eq, dx]
    | some x =>
      cases hy : st.source frame.ordinals.head? b with
      | none => simp [policy, hx, hy, decode_eq]
      | some right =>
        cases dy : decodeBits right with
        | none => simp [policy, hx, hy, decode_eq, dy]
        | some y =>
          have eq := mul_policy ctx frame offset dst high a b st left right x y hx hy
            (by simp [decode_eq, dx]) (by simp [decode_eq, dy])
          rw [eq]
          simp [dx, dy, encoded]

/-- C rejects negative PEEK and TAKE arguments with its unsigned depth test. -/
theorem index_fits (w : UInt64) (depth : UInt16) :
    w.toNat < depth.toNat ↔ 0 ≤ signed w ∧ (signed w).toNat < depth.toNat := by
  have hw := w.toNat_lt
  have hd := depth.toNat_lt
  unfold signed
  split <;> omega

theorem index_toNat (w : UInt64) (depth : UInt16) (h : w.toNat < depth.toNat) :
    (signed w).toNat = w.toNat := by
  have hd := depth.toNat_lt
  simp [signed, show w.toNat < 2 ^ 63 by omega]

theorem indexed_step (take : Bool) (ctx : Context) (frame : ExecFrame) (off dst : Nat)
    (sel : UInt8) (st : Machine) (depth : UInt16) (size : st.stack.length = depth.toNat) :
    policy ctx frame off dst [if take then 0x18 else 0x17,sel] st = (do
      let w ← decodeBits (← st.source frame.ordinals.head? sel)
      guard (w.toNat < depth.toNat)
      let i := w.toNat
      let cell ← st.stack[i]?
      let paid ← st.debit (units cell.length + if take then i else 0)
      let next := if take then { paid with stack := paid.stack.eraseIdx i } else paid
      next.write dst cell) := by
  rw [CPolicyStack.peek_take_policy]
  cases src : st.source frame.ordinals.head? sel with
  | none => rfl
  | some arg =>
    simp only [bind, Option.bind_some, decode_eq]
    cases dec : decodeBits arg with
    | none => rfl
    | some w =>
      by_cases h : w.toNat < depth.toNat
      · have pos := ((index_fits w depth).mp h).1
        simp [guard, h, pos, index_toNat w depth h]
      · by_cases pos : 0 ≤ signed w
        · have missing : st.stack[(signed w).toNat]? = none := by
            apply List.getElem?_eq_none
            rw [size]
            apply Nat.le_of_not_gt
            intro inRange
            exact h ((index_fits w depth).mpr ⟨pos, inRange⟩)
          simp [guard, h, pos, missing, failure, Alternative.failure]
        · simp [guard, h, pos, failure, Alternative.failure]

end RegScript.VM.CPolicyWords
