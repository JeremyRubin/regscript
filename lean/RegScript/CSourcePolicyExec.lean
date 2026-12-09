import RegScript.CSourcePolicyStackAt
import RegScript.CSourcePolicyExecRoute
import RegScript.CSourceCurveCursor
import RegScript.CSourcePolicyExecEffects
import RegScript.CSourcePolicyExecBytes
import RegScript.CSourcePolicyExecHash
import RegScript.CSourcePolicyExecLiteral
import RegScript.CSourcePolicyExecArithmetic
import RegScript.CSourcePolicyExecTimelock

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
  | .toAlt => PolicyStack.toAlt e s ord
  | .fromAlt => PolicyStack.fromAlt e s dst
  | .stackAt => PolicyStack.indexed e s ord dst (kind == 0x18)
  | .reserved => reserved s
  | .move => move e s ord dst
  | .size => size e s ord dst
  | .depth => depth e s dst
  | .equal => equal e s ord dst
  | .literal => Literal.call e s dst (kind == 0)
  | .loadCurve => CurveExec.load e s
  | .schnorr => CurveExec.schnorr e s ord dst
  | .arithmetic => Arithmetic.call e s ord dst kind
  | .timelock => Timelock.call e s ord kind
  | .hash => Hash.call e s ord dst kind
  | .byteop => byteOp e s ord dst kind
  | .binaryTruth => truthOp e s ord dst kind true
  | .unaryTruth => truthOp e s ord dst kind false
  | _ => none

theorem call_span (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (kind : UInt8)
    {t : State σ} (h : call e s ord dst kind = some t) : t.code.toSpan = s.code.toSpan := by
  have keeps : KeepsSpan s (call e s ord dst kind) := by
    unfold call
    cases route kind <;> first | exact fun _ eq => by contradiction | skip
    case toAlt => exact PolicyStack.toAlt_span e s ord
    case fromAlt => exact PolicyStack.fromAlt_span e s dst
    case stackAt => exact PolicyStack.indexed_span e s ord dst _
    case reserved =>
      simp only [reserved, Reader.take_eq]
      split <;> simp [KeepsSpan, Reader.skip]
    case move =>
      apply keepsOperand
      exact fun _ _ => keepBind _ _ fun _ => keepsWrite _ _ _ _
    case size =>
      apply keepsOperand
      exact fun _ _ => keepsWord _ _ _ _
    case literal => exact Literal.keeps _ _ _ _
    case loadCurve => exact CurveExec.load_span e s
    case schnorr => exact CurveExec.schnorr_span e s ord dst
    case arithmetic => exact Arithmetic.keeps _ _ _ _ _
    case timelock => exact Timelock.call_span _ _ _ _
    case hash => exact Hash.keeps _ _ _ _ _
    case byteop => exact keepsByteOp _ _ _ _ _
    case depth => exact keepsWord _ _ _ _
    case equal =>
      apply keepsInputs
      exact fun _ _ _ => keepBind _ _ fun _ => keepsBool _ _ _ _
    case unaryTruth => exact keepsTruth _ _ _ _ _ _
    case binaryTruth => exact keepsTruth _ _ _ _ _ _
  exact keeps t h

/-- Framed policy instructions covered by the resident implementation.
The walker has already checked the zero-destination marker. -/
inductive Supports : Nat → UInt8 → Bytes → Prop where
  | peek (dst : Nat) (a : UInt8) : Supports dst 0x17 [a]
  | take (dst : Nat) (a : UInt8) : Supports dst 0x18 [a]
  | toAlt (a : UInt8) : Supports 0 0x19 [a]
  | fromAlt (dst : Nat) : Supports dst 0x1a []
  | truth (dst : Nat) (a : UInt8) : Supports dst 0x03 [a]
  | not (dst : Nat) (a : UInt8) : Supports dst 0x0a [a]
  | verify (a : UInt8) : Supports 0 0x13 [a]
  | boolAnd (dst : Nat) (a b : UInt8) : Supports dst 0x08 [a,b]
  | boolOr (dst : Nat) (a b : UInt8) : Supports dst 0x09 [a,b]
  | equal (dst : Nat) (a b : UInt8) : Supports dst 0x02 [a,b]
  | xor (dst : Nat) (a b : UInt8) : Supports dst 0x25 [a,b]
  | and (dst : Nat) (a b : UInt8) : Supports dst 0x26 [a,b]
  | or (dst : Nat) (a b : UInt8) : Supports dst 0x27 [a,b]
  | invert (dst : Nat) (a : UInt8) : Supports dst 0x28 [a]
  | reverse (dst : Nat) (a : UInt8) : Supports dst 0x29 [a]
  | ripemd160 (dst : Nat) (a : UInt8) : Supports dst 0x0c [a]
  | sha1 (dst : Nat) (a : UInt8) : Supports dst 0x0d [a]
  | hash256 (dst : Nat) (a : UInt8) : Supports dst 0x0e [a]
  | hash160 (dst : Nat) (a : UInt8) : Supports dst 0x0f [a]
  | arg (dst : Nat) : Supports dst 1 []
  | const (dst : Nat) (args v : Bytes) (n : Nat) (parse : readCompact args = some (n,v))
      (len : v.length = n) : Supports dst 0 args
  | load (enc : CurveLoad.Encoding) : Supports 0 0x23 enc.bytes
  | schnorr (dst : Nat) (a b c : UInt8) : Supports dst 0x24 [a,b,c]
  | add (dst : Nat) (a b : UInt8) : Supports dst 0x04 [a,b]
  | sub (dst : Nat) (a b : UInt8) : Supports dst 0x05 [a,b]
  | numEqual (dst : Nat) (a b : UInt8) : Supports dst 0x06 [a,b]
  | lt (dst : Nat) (a b : UInt8) : Supports dst 0x07 [a,b]
  | mul (dst : Nat) (hi a b : UInt8) : Supports dst 0x20 [hi,a,b]
  | absHeight (a : UInt8) : Supports 0 0x11 [a]
  | relBlocks (a : UInt8) : Supports 0 0x12 [a]
  | absTime (a : UInt8) : Supports 0 0x1c [a]
  | relTime512 (a : UInt8) : Supports 0 0x1d [a]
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
  | peek dst a => exact PolicyStack.indexed_eq e s ord frame offset dst false a tail good small wire ordinal
  | take dst a => exact PolicyStack.indexed_eq e s ord frame offset dst true a tail good small wire ordinal
  | toAlt a => exact PolicyStack.toAlt_eq e s ord frame offset a tail good small wire ordinal
  | fromAlt dst => exact PolicyStack.fromAlt_eq e s frame offset dst tail good small wire
  | truth dst a =>
    exact truthOp_eq e s ord dst .truth a 0 tail frame offset good small wire (by intro h; contradiction) ordinal
  | not dst a =>
    exact truthOp_eq e s ord dst .not a 0 tail frame offset good small wire (by intro h; contradiction) ordinal
  | verify a =>
    exact truthOp_eq e s ord 0 .verify a 0 tail frame offset good small wire (by simp) ordinal
  | boolAnd dst a b =>
    exact truthOp_eq e s ord dst .both a b tail frame offset good small wire (by intro h; contradiction) ordinal
  | boolOr dst a b =>
    exact truthOp_eq e s ord dst .either a b tail frame offset good small wire (by intro h; contradiction) ordinal
  | equal dst a b =>
    exact equal_eq e s ord dst a b tail frame offset good small wire ordinal
  | xor dst a b => exact byteOp_eq e s ord dst .xor a b tail frame offset good small wire ordinal
  | and dst a b => exact byteOp_eq e s ord dst .and a b tail frame offset good small wire ordinal
  | or dst a b => exact byteOp_eq e s ord dst .or a b tail frame offset good small wire ordinal
  | invert dst a => exact byteOp_eq e s ord dst .invert a 0 tail frame offset good small wire ordinal
  | reverse dst a => exact byteOp_eq e s ord dst .reverse a 0 tail frame offset good small wire ordinal
  | ripemd160 dst a => exact Hash.call_eq e s ord dst .ripemd160 a tail frame offset good small wire ordinal
  | sha1 dst a => exact Hash.call_eq e s ord dst .sha1 a tail frame offset good small wire ordinal
  | hash256 dst a => exact Hash.call_eq e s ord dst .hash256 a tail frame offset good small wire ordinal
  | hash160 dst a => exact Hash.call_eq e s ord dst .hash160 a tail frame offset good small wire ordinal
  | const dst args v n parse len => exact Literal.const_eq e s dst args v tail n frame offset good small parse len wire
  | arg dst =>
    change s.code.unread e.program = tail at wire
    subst tail
    exact Literal.arg_eq e s dst frame offset good small
  | load enc => exact CurveExec.load_eq e s frame offset enc tail good small wire
  | schnorr dst a b c => exact CurveExec.schnorr_eq e s ord frame offset dst a b c tail good small wire ordinal.symm
  | add dst a b => exact Arithmetic.call_regular e s ord dst .add a b tail frame offset good wire (by decide) ordinal
  | sub dst a b => exact Arithmetic.call_regular e s ord dst .sub a b tail frame offset good wire (by decide) ordinal
  | numEqual dst a b => exact Arithmetic.call_regular e s ord dst .numEqual a b tail frame offset good wire (by decide) ordinal
  | lt dst a b => exact Arithmetic.call_regular e s ord dst .lt a b tail frame offset good wire (by decide) ordinal
  | mul dst hi a b => exact Arithmetic.call_mul e s ord dst hi a b tail frame offset good small wire ordinal
  | absHeight a => exact Timelock.call_eq e s ord .height frame offset a tail good wire ordinal
  | relBlocks a => exact Timelock.call_eq e s ord .blocks frame offset a tail good wire ordinal
  | absTime a => exact Timelock.call_eq e s ord .time frame offset a tail good wire ordinal
  | relTime512 a => exact Timelock.call_eq e s ord .intervals frame offset a tail good wire ordinal
  | res1 a => exact reserved_eq e s good wire
  | res2 a => exact reserved_eq e s good wire
  | size dst a => exact size_eq e s ord dst frame offset good wire ordinal
  | depth dst =>
    change s.code.unread e.program = tail at wire
    subst tail
    exact depth_eq e s dst frame offset good
  | move dst a => exact move_eq e s ord dst frame offset good small wire ordinal

end RegScript.CSource.PolicyExec
