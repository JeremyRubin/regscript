import RegScript.Nano.Control.AtomBytes
import RegScript.Nano.Arithmetic.Arm
import RegScript.Nano.Raw.Verifier
import RegScript.Nano.Mounted.Timelock

set_option maxRecDepth 8192
namespace RegScript.NanoBase.RawSpend
open CandidateProbe OperandFrame ControlBranch TapeWalk VM

private abbrev work := WalkTransaction.width+WalkCurve.width

private theorem readByte (pins : Fin 8 → Fin m) (k : UInt8) (f : Frame m) (body : Nat → Plan m)
    (byte : octet f pins=k) : eval (.word pins 255 body) f=eval (body k.toNat) f := by
  change (if (octet f pins).toNat≤255 then eval (body (octet f pins).toNat) f else none)=_
  rw [byte,if_pos (by have := k.toNat_lt;omega)]

private theorem readPolicy (s : PresentedFrame.Shape) (cells extra : Nat)
    (op : UInt8) (h : UInt8) (family : h.toNat/16=11) (pc len : Nat) (f : Frame (PresentedExecution.Machine s cells extra))
    (next : Handlers (PresentedExecution.Machine s cells extra))
    (byte : octet f ((PresentedWalk.pins s 64 cells (PresentedExecution.workspace extra)).bytes (pc+1))=op)
    (used : (∃ mode : CTimelock.Mode,op=mode.op) ∨ op=35 ∨ op=36) :
    let chosen := PresentedExecution.handlers s cells extra next
    eval ((PresentedWalk.arms s 64 cells (PresentedExecution.workspace extra) (by decide) chosen).policy h op pc len) f=
      eval (next.ordinary h pc len) f := by
  let p := PresentedExecution.ports s cells extra
  have arithmetic : ¬WalkArithmetic.handles op.toNat ∧ ¬(44≤op.toNat ∧ op.toNat≤46) ∧
      WalkOrdinary.decode op.toNat=none ∧ ¬(24≤op.toNat ∧ op.toNat≤26) := by
    rcases used with ⟨mode,rfl⟩|rfl|rfl
    · cases mode <;> decide
    · decide
    · decide
  dsimp only
  delta PresentedWalk.arms
  simp only [if_neg arithmetic.1,if_neg arithmetic.2.1,arithmetic.2.2.1,if_neg arithmetic.2.2.2]
  simp only [PresentedExecution.handlers,WalkHashOps.plan,family]
  change eval (.word ((PresentedWalk.pins s 64 cells (PresentedExecution.workspace extra)).bytes (pc+1)) 255 _) f=_
  rw [readByte _ op f _ byte]
  have notHash : op.toNat≠14 := by rcases used with ⟨mode,rfl⟩|rfl|rfl <;> first | decide | cases mode <;>decide
  simp only [if_neg notHash,WalkFields.plan,family]
  change eval (.word ((PresentedWalk.pins s 64 cells (PresentedExecution.workspace extra)).bytes (pc+1)) 255 _) f=_
  rw [readByte _ op f _ byte]
  have other : ReleaseSliceFields.policyForm op = none := by
    rcases used with ⟨mode,rfl⟩|rfl|rfl <;> first | rfl | cases mode <;> rfl
  have plain : ReleaseProduct.handles op = false := by
    rcases used with ⟨mode,rfl⟩|rfl|rfl <;> first | decide | cases mode <;> decide
  simp only [UInt8.ofNat_toNat,other,plain,Bool.false_eq_true,if_false,family,if_neg (by decide : ¬11=10),WalkPayload.plan]
  change eval (.word ((PresentedWalk.pins s 64 cells (PresentedExecution.workspace extra)).bytes (pc+1)) 255 _) f=_
  rw [readByte _ op f _ byte]
  rcases used with ⟨mode,rfl⟩|rfl|rfl
  · cases mode <;> rfl
  · rfl
  · rfl

/-- Every dispatcher between the scanner and the raw transaction arm
selects the same timelock or curve policy operation. -/
theorem rawExtensionRoute (s : PresentedFrame.Shape) (t : TransactionFields.Shape) (defs : Bool)
    (call : Call (Machine t s work)) (pc len : Nat) (refs : List (Ordinal _)) (ifs : Nat) (f : Frame (Machine t s work))
    (h op : UInt8) (family : h.toNat/16=11) (used : (∃ mode : CTimelock.Mode,op=mode.op) ∨ op=35 ∨ op=36) :
    let extra := storage t work
    let tape := PresentedWalk.pins s 64 cells (PresentedExecution.workspace extra)
    let arm := PresentedWalk.arms s 64 cells (PresentedExecution.workspace extra) (by decide) (PresentedExecution.handlers s cells extra (handlers t s))
    octet f (tape.bytes pc)=h → octet f (tape.bytes (pc+1))=op →
    eval (atom tape arm defs call pc len refs ifs) f=eval ((handlers t s).ordinary h pc len) f := by
  dsimp only
  intro hd sel
  rw [TapeBytes.policy _ _ _ _ _ _ _ _ _ _ _ hd sel family (by
    rcases used with ⟨mode,rfl⟩|rfl|rfl <;> first | decide | cases mode <;> decide)]
  exact readPolicy s cells _ op h family pc len f _ sel used

/-- Every dispatcher between the scanner and the raw transaction arm
selects the same located, explicit or timelock policy operation. -/
theorem rawPolicyRoute (s : PresentedFrame.Shape) (t : TransactionFields.Shape) (defs : Bool)
    (call : Call (Machine t s work)) (pc len : Nat) (refs : List (Ordinal _)) (ifs : Nat) (f : Frame (Machine t s work))
    (h op : UInt8) (family : h.toNat/16=11) (used : ∃ mode : CTimelock.Mode,op=mode.op) :
    let extra := storage t work
    let tape := PresentedWalk.pins s 64 cells (PresentedExecution.workspace extra)
    let arm := PresentedWalk.arms s 64 cells (PresentedExecution.workspace extra) (by decide) (PresentedExecution.handlers s cells extra (handlers t s))
    octet f (tape.bytes pc)=h → octet f (tape.bytes (pc+1))=op →
    eval (atom tape arm defs call pc len refs ifs) f=eval ((handlers t s).ordinary h pc len) f := rawExtensionRoute s t defs call pc len refs ifs f h op family (.inl used)

/-- The base SIGHASH family bypasses the value, expression and hash
opcode dispatchers and enters the raw transaction/cache body. -/
theorem signatureRoute (s : PresentedFrame.Shape) (t : TransactionFields.Shape) (defs : Bool)
    (call : Call (Machine t s work)) (pc len : Nat) (refs : List (Ordinal _)) (ifs : Nat) (f : Frame (Machine t s work))
    (h : UInt8) (family : h.toNat/16=13) :
    let extra := storage t work
    let tape := PresentedWalk.pins s 64 cells (PresentedExecution.workspace extra)
    let arm := PresentedWalk.arms s 64 cells (PresentedExecution.workspace extra) (by decide) (PresentedExecution.handlers s cells extra (handlers t s))
    octet f (tape.bytes pc)=h → eval (atom tape arm defs call pc len refs ifs) f=eval ((handlers t s).ordinary h pc len) f := by
  dsimp only;intro hd
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ _ _ hd (by omega)]
  delta PresentedWalk.arms
  simp only [PresentedExecution.handlers,WalkHashOps.plan,WalkFields.plan,WalkPayload.plan,
    family,if_neg (by decide : ¬13=12),if_neg (by decide : ¬13=10)]

end RegScript.NanoBase.RawSpend
