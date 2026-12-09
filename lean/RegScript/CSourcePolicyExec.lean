import RegScript.CSourcePolicyExecRoute
import RegScript.CSourcePolicyExecEffects
import RegScript.CSourcePolicyExecScalar

namespace RegScript.CSource.PolicyExec
open VM MixedExec

private def reserved (s : State σ) : Option (State σ) :=
  let (ok, code, _) := Reader.take 1 s.code (some ⟨none, 0⟩)
  if ok then some {s with code} else none

private def move (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) :=
  withOperand e.fetch e s ord fun v next => do
    let w ← pay (Charge.spanUnits e.abi (borrowLen v) 8) next.work
    writeBorrow e {next with work := w} dst v

def call (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (kind : UInt8) :
    Option (State σ) :=
  match route kind with
  | .reserved => reserved s
  | .move => move e s ord dst
  | .size => size e s ord dst
  | .depth => depth e s dst
  | _ => none

/-- Framed policy instructions covered by the resident implementation.
The walker has already checked the zero-destination marker. -/
inductive Supports : Nat → UInt8 → Bytes → Prop where
  | res1 (a : UInt8) : Supports 0 0x1e [a]
  | res2 (a : UInt8) : Supports 0 0x1f [a]
  | size (dst : Nat) (a : UInt8) : Supports dst 0x0b [a]
  | depth (dst : Nat) : Supports dst 0x16 []
  | move (dst : Nat) (a : UInt8) : Supports dst 0x15 [a]

private theorem reserved_eq (e : Env σ) (s : State σ) {sizeMax budget : Nat}
    (good : Valid e s sizeMax budget) {sel : UInt8} {tail : Bytes}
    (wire : s.code.unread e.program = sel :: tail) :
    Option.Rel (Post e tail sizeMax budget) (reserved s) (some (view e s)) := by
  obtain ⟨code, stream, owns, resident, balance, agrees⟩ := good
  have n := Reader.unread_length code
  rw [wire] at n
  have fits : 1 ≤ s.code.len - s.code.pos := by simp at n; omega
  simp only [reserved, Reader.take_eq, fits, ↓reduceIte]
  exact .some ⟨by simp [Reader.unread_skip, wire], ⟨Reader.skip_live code fits, stream, owns,
    resident, balance, agrees⟩, rfl⟩

private theorem move_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat)
    (frame : ExecFrame) (offset : Nat) {sizeMax budget : Nat} (good : Valid e s sizeMax budget)
    (small : budget < 2^32) {sel : UInt8} {tail : Bytes} (wire : s.code.unread e.program = sel :: tail)
    (ordinal : ord.map UInt8.toNat = frame.ordinals.head?) :
    Option.Rel (Post e tail sizeMax budget) (move e s ord dst)
      (policy e.ctx frame offset dst [0x15,sel] (view e s)) := by
  rw [CPolicyScalar.move_eq, ← ordinal]
  apply withOperand_eq e.fetch e s ord e.sized good wire
  intro code v bs endCode valid input value length
  rw [borrowLen_eq input, value, Charge.spanUnits_eq _ _ length]
  apply relBind (pay_eq e {s with code} (units bs.length) valid small)
  intro work vm h
  rw [← h.2, ← value]
  simpa only [endCode] using writeBorrow_eq e {s with code, work} dst v h.1 input

theorem call_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (frame : ExecFrame)
    (offset dst : Nat) (kind : UInt8) (args tail : Bytes)
    (supported : Supports dst kind args) {sizeMax budget : Nat} (good : Valid e s sizeMax budget)
    (small : budget < 2^32) (wire : s.code.unread e.program = args ++ tail)
    (ordinal : ord.map UInt8.toNat = frame.ordinals.head?) :
    Option.Rel (Post e tail sizeMax budget) (call e s ord dst kind)
      (policy e.ctx frame offset dst (kind :: args) (view e s)) := by
  cases supported with
  | res1 a => exact reserved_eq e s good wire
  | res2 a => exact reserved_eq e s good wire
  | size dst a => exact size_eq e s ord dst frame offset good wire ordinal
  | depth dst =>
    change s.code.unread e.program = tail at wire
    subst tail
    exact depth_eq e s dst frame offset good
  | move dst a => exact move_eq e s ord dst frame offset good small wire ordinal

end RegScript.CSource.PolicyExec
