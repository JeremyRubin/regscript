import RegScript.CSource.Value.DigitLoop
import RegScript.CSource.Physical.Consume
import RegScript.CSource.Physical.Lowering
import RegScript.CSource.Physical.Result

namespace RegScript.CSource.Physical
open VM ReleaseWords ResidentRegisters

namespace Digits
open DigitProgram

variable {ctx : Invocation}

/-- Only the captured span length is needed before the debit. -/
private def prepare (len : Nat) : ReleaseMachine.Op Args := do
  let offset ← ReleaseMachine.codeByte
  let width ← ReleaseMachine.codeByte
  let count ← ReleaseMachine.codeByte
  let a : Args := ⟨offset,width,count⟩
  let cost ← liftM (charge .word64 a len).join
  ReleaseMachine.debit cost
  return a

private def beforeLoop (len : Nat) :
    {act : Action ctx (prepare len) // Preserves act.run} := by
  unfold prepare
  apply readBind codeByte preserves_byte
  intro offset
  apply readBind codeByte preserves_byte
  intro width
  apply readBind codeByte preserves_byte
  intro count
  apply readBind (liftAction _) (preserves_lift _)
  intro cost
  apply readBind (debit cost) (preserves_debit cost)
  exact fun _ => ⟨pureAction _,preserves_pure _⟩

private def finish (dst : Nat) (v : Bytes) (a : Args) : ReleaseMachine.Op Unit := do
  let out ← liftM (output .word64 v a (List.replicate 64 0))
  ReleaseMachine.write dst out

private def checked (dst : Nat) (v : Bytes) : ReleaseMachine.Op Unit := do
  let off ← ReleaseMachine.codeByte
  let width ← ReleaseMachine.codeByte
  let count ← ReleaseMachine.codeByte
  let out ← liftM (ReleaseMachine.digitsOut true v off.toNat width count.toNat)
  ReleaseMachine.debit count.toNat
  ReleaseMachine.write dst out

private theorem checked_eq (dst : Nat) (v : Bytes) (small : v.length ≤ 520) :
    checked dst v = (prepare v.length >>= finish dst v) := by
  unfold checked prepare
  simp only [bind_assoc,pure_bind]
  apply bind_same
  intro off
  apply bind_same
  intro width
  apply bind_same
  intro count
  let a : Args := ⟨off,width,count⟩
  rw [charge_eq _ _ small]
  by_cases ok : a.fits v.length
  · rw [if_pos ok,finish,output_eq _ ok _ (by simp)]
    simp only [ReleaseMachine.digitsOut,guard,↓reduceIte,
      show ValueDigits.fits off.toNat width.toNat count.toNat v.length = true from ok]
    rfl
  · rw [if_neg ok]
    simp only [ReleaseMachine.digitsOut,guard,↓reduceIte,
      show ¬ ValueDigits.fits off.toNat width.toNat count.toNat v.length = true from ok]
    rfl

private def fillAndWrite (dst : Nat) (v : Bytes) (a : Args) : Action ctx (finish dst v a) :=
  bindAction (liftAction _) fun out => write dst out

end Digits

def digits (ord : Option Nat) (dst : Nat) : Action ctx (ReleaseMachine.digits true ord dst) := by
  unfold ReleaseMachine.digits
  normalizeOpcode
  exact (operandInput ord).consume (fun h => operand_size h) Digits.beforeLoop
    (Digits.fillAndWrite dst) (Digits.checked_eq dst)

end RegScript.CSource.Physical
