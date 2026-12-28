import RegScript.Nano.Symbolic.Timelock
import RegScript.Nano.Symbolic.PackCompact
import RegScript.Nano.Symbolic.StreamLiteral
import RegScript.Nano.Symbolic.ByteOp
import RegScript.Nano.Symbolic.Domain
import RegScript.Nano.Symbolic.Product
import RegScript.Nano.Symbolic.SliceFrame

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide CSource.ReleaseRoute
open ReleaseMachine (Host)

def byteKind (op : UInt8) : VM.CPolicyBytes.Kind :=
  match op with
  | 0x25 => .xor
  | 0x26 => .and
  | 0x27 => .or
  | 0x28 => .invert
  | _ => .reverse

private theorem byteKind_code (op : UInt8) (h : wireArm op = .byteop) :
    (byteKind op).code = op := by
  have codes : ∀ i : Fin 256, wireArm i.val.toUInt8 = .byteop →
      (byteKind i.val.toUInt8).code = i.val.toUInt8 := by decide +kernel
  simpa using codes ⟨op.toNat, op.toNat_lt⟩ (by simpa using h)

def reserved : Handler := nextByte fun _ => lastStep Paths.done

theorem reserved_eq (env : BVExpr.Assignment) (ctx : VM.Context) :
    Correct env ctx reserved (do let _ ← ReleaseMachine.codeByte; pure ()) := by
  unfold reserved
  apply nextByte_eq
  intro _
  apply lastStep_eq
  exact fun _ _ _ h => .some h

def lockMode (op : UInt8) : VM.CTimelock.Mode :=
  match op with
  | 0x11 => .height
  | 0x12 => .blocks
  | 0x1c => .time
  | _ => .intervals

private theorem lockMode_code (op : UInt8) (h : wireArm op = .timelock) :
    (lockMode op).op = op := by
  have codes : ∀ i : Fin 256, wireArm i.val.toUInt8 = .timelock →
      (lockMode i.val.toUInt8).op = i.val.toUInt8 := by decide +kernel
  simpa using codes ⟨op.toNat, op.toNat_lt⟩ (by simpa using h)

abbrev Schnorr := Host → List Nat → Nat → Handler

def arm (p : Schnorr) (host : Host) (os : List Nat) (op : UInt8) (dst : Nat) : Handler :=
  match wireArm op with
  | .literal => if op = 0 then inlineBytes dst else streamLiteral dst
  | .boundary =>
    if op = 0x2a then load32 dst
    else if op = 0x2b then loadCompact dst
    else if op = 0x2c then packCompact os dst
    else if op = 0x2d then unpackOp os dst
    else packOp os dst
  | .arithmetic => arithmetic os op dst
  | .byteop => byteOp os dst (byteKind op)
  | .equal => equalOp os dst
  | .binaryTruth => binaryTruth os op dst
  | .unaryTruth => unaryTruth os op dst
  | .size => sizeValue host.program os dst
  | .move => moveValue os dst
  | .timelock => timelock host.context os (lockMode op)
  | .reserved => reserved
  | .loadCurve => curve host
  | .schnorr => p host os dst
  | .reject => fun _ _ => .reject

def SchnorrCorrect (p : Schnorr) (env : BVExpr.Assignment) (host : Host) : Prop :=
  ∀ os dst, Correct env host.context (p host os dst)
    (ReleaseMachine.verifySchnorr false host os dst)

theorem arm_eq {p : Schnorr} {env : BVExpr.Assignment} {host : Host}
    (ok : SchnorrCorrect p env host) (os : List Nat) (op : UInt8) (dst : Nat) :
    Correct env host.context (arm p host os op dst)
      (ReleaseMachine.runArm false host os op dst (wireArm op)) := by
  unfold arm
  cases route : wireArm op with
  | literal =>
    simp only
    split
    · subst op; exact inlineBytes_eq dst
    · exact streamLiteral_eq env host os op dst (by assumption)
  | boundary =>
    simp only
    split
    · subst op; exact load32_eq os dst
    split
    · subst op; exact loadCompact_eq os dst
    split
    · subst op; exact packCompact_eq os dst
    split
    · subst op; exact unpackOp_eq os dst
    · have casesOnly : ∀ i : Fin 256, wireArm i.val.toUInt8 = .boundary →
          i.val.toUInt8 = 0x2a ∨ i.val.toUInt8 = 0x2b ∨ i.val.toUInt8 = 0x2c ∨
          i.val.toUInt8 = 0x2d ∨ i.val.toUInt8 = 0x2e := by decide +kernel
      have tags := casesOnly ⟨op.toNat, op.toNat_lt⟩ (by simpa using route)
      simp at tags
      have last : op = 0x2e := by grind
      subst op
      exact packOp_eq os dst
  | arithmetic => exact arithmetic_eq env host.context os op dst
  | byteop =>
    have result := byteArm_eq env host os dst (byteKind op)
    rw [byteKind_code op route] at result
    exact result
  | equal => exact equalOp_eq os dst
  | binaryTruth => exact binaryTruth_eq os op dst
  | unaryTruth => exact unaryTruth_eq os op dst
  | size => exact sizeValue_eq host.program os dst
  | move => exact moveValue_eq os dst
  | timelock =>
    have result := timelock_eq env host os (lockMode op) dst
    rw [lockMode_code op route] at result
    exact result
  | reserved => exact reserved_eq env host.context
  | loadCurve => exact curve_eq env host
  | schnorr => exact ok os dst
  | reject => intro args s t _; exact .none

def policy (p : Schnorr) (host : Host) (os : List Nat) (dst : Nat) : Handler :=
  nextByte fun op =>
    match ReleaseSliceFields.policyForm op with
    | some form => Slice.handler host.program form os dst
    | none =>
      if ReleaseProduct.handles op then product os op dst
      else arm p host os op dst

theorem policy_eq {p : Schnorr} {env : BVExpr.Assignment} {host : Host}
    (ok : SchnorrCorrect p env host) (os : List Nat) (offset dst : Nat) :
    Correct env host.context (policy p host os dst)
      (ReleaseMachine.policy host os offset dst) := by
  unfold policy ReleaseMachine.policy
  apply nextByte_eq
  intro op
  cases ReleaseSliceFields.policyForm op with
  | some form => exact Slice.handler_eq _ _ _ _ _ _
  | none =>
    simp only
    split
    · exact product_eq os op dst
    · exact arm_eq ok os op dst

end RegScript.NanoBase.Symbolic.Frame
