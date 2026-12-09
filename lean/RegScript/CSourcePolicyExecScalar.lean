import RegScript.CSourcePolicyExecEffects
import RegScript.CSourcePolicyExecWord
import RegScript.CPolicyScalar

namespace RegScript.CSource.PolicyExec
open VM MixedExec

def writeBytes (e : Env σ) (s : State σ) (dst : Nat) (bs : Bytes) :=
  writeBorrow e s dst (.array bs 0 bs.length)

theorem writeBytes_eq (e : Env σ) (s : State σ) (dst : Nat) (bs : Bytes)
    {sizeMax budget : Nat} (good : Valid e s sizeMax budget) :
    Option.Rel (Post e (s.code.unread e.program) sizeMax budget) (writeBytes e s dst bs)
      ((view e s).write dst bs) := by
  simpa [writeBytes, Operand.Borrow.bytes] using
    writeBorrow_eq e s dst (.array bs 0 bs.length) good (by simp [Operand.Borrow.valid])

def putWord (e : Env σ) (s : State σ) (dst : Nat) (bits : UInt64) :=
  (Word.encode bits).bind (writeBytes e s dst)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem encodeSmall : ∀ n : Fin 1001,
    Word.encode n.val.toUInt64 = some (PolicyNumber.encode (Int.ofNat n.val)) := by decide +kernel

theorem putSmall_eq (e : Env σ) (s : State σ) (dst n : Nat) (bound : n ≤ 1000)
    {sizeMax budget : Nat} (good : Valid e s sizeMax budget) :
    Option.Rel (Post e (s.code.unread e.program) sizeMax budget) (putWord e s dst n.toUInt64)
      ((view e s).write dst (PolicyNumber.encode (Int.ofNat n))) := by
  have enc := encodeSmall ⟨n, by omega⟩
  simpa [putWord, enc] using writeBytes_eq e s dst (PolicyNumber.encode (Int.ofNat n)) good

def putBool (e : Env σ) (s : State σ) (dst : Nat) (b : Bool) :=
  (Word.encodeBool b).bind (writeBytes e s dst)

theorem putBool_eq (e : Env σ) (s : State σ) (dst : Nat) (b : Bool)
    {sizeMax budget : Nat} (good : Valid e s sizeMax budget) :
    Option.Rel (Post e (s.code.unread e.program) sizeMax budget) (putBool e s dst b)
      ((view e s).write dst (boolValue b)) := by
  simpa [putBool, Word.encodeBool_eq] using writeBytes_eq e s dst (boolValue b) good

def size (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) :=
  withOperand e.fetch e s ord fun v next => putWord e next dst (borrowLen v).toUInt64

def depth (e : Env σ) (s : State σ) (dst : Nat) :=
  putWord e s dst s.cells.mainCount.toNat.toUInt64

theorem size_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat)
    (frame : ExecFrame) (offset : Nat) {sizeMax budget : Nat} (good : Valid e s sizeMax budget)
    {sel : UInt8} {tail : Bytes} (wire : s.code.unread e.program = sel :: tail)
    (ordinal : ord.map UInt8.toNat = frame.ordinals.head?) :
    Option.Rel (Post e tail sizeMax budget) (size e s ord dst)
      (policy e.ctx frame offset dst [0x0b,sel] (view e s)) := by
  change Option.Rel _ _ (((view e s).source frame.ordinals.head? sel).bind fun v =>
    (view e s).write dst (PolicyNumber.encode (Int.ofNat v.length)))
  rw [← ordinal]
  apply withOperand_eq e.fetch e s ord e.sized good wire
  intro code v bs endCode valid input value length
  rw [borrowLen_eq input, value]
  simpa only [endCode, view, BaseExec.machine] using putSmall_eq e {s with code} dst bs.length (by omega) valid

theorem depth_eq (e : Env σ) (s : State σ) (dst : Nat)
    (frame : ExecFrame) (offset : Nat) {sizeMax budget : Nat} (good : Valid e s sizeMax budget) :
    Option.Rel (Post e (s.code.unread e.program) sizeMax budget) (depth e s dst)
      (policy e.ctx frame offset dst [0x16] (view e s)) := by
  obtain ⟨free, owns⟩ := good.2.2.1
  have part := owns.owners.partition.length_eq
  have cap := owns.owners.capacity
  change s.cells.used.toNat ≤ 1000 at cap
  simp [Native.Store.mainIds, Native.Store.altIds, Dest.observe] at part
  have len : (view e s).stack.length = s.cells.mainCount.toNat := by
    simp [view, BaseExec.machine, Native.Store.view, Native.Store.mainIds, Dest.observe]
  change Option.Rel _ _ ((view e s).write dst (PolicyNumber.encode (Int.ofNat (view e s).stack.length)))
  rw [len]
  exact putSmall_eq e s dst _ (by omega) good

end RegScript.CSource.PolicyExec
