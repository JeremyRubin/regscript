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
private def prepare (hi lo offset : UInt8) (len : Nat) : ReleaseMachine.Op Args := do
  let cost ← liftM (packedCharge .word64 hi lo offset len).join
  ReleaseMachine.debit cost
  return (unpack hi lo offset).2

private def beforeLoop (hi lo offset : UInt8) (len : Nat) :
    {act : Action ctx (prepare hi lo offset len) // Preserves act.run} := by
  unfold prepare
  apply readBind (liftAction _) (preserves_lift _)
  intro cost
  apply readBind (debit cost) (preserves_debit cost)
  exact fun _ => ⟨pureAction _,preserves_pure _⟩

private def finish (dst : Nat) (v : Bytes) (a : Args) : ReleaseMachine.Op Unit := do
  let out ← liftM (output .word64 v a (List.replicate 64 0))
  ReleaseMachine.write dst out

private def checked (dst : Nat) (a : Args) (v : Bytes) : ReleaseMachine.Op Unit := do
  let out ← liftM (ReleaseMachine.digitsOut true v a.offset.toNat a.width a.count.toNat)
  ReleaseMachine.debit a.count.toNat
  ReleaseMachine.write dst out

private theorem checked_eq (dst : Nat) (hi lo offset : UInt8) (v : Bytes) (small : v.length ≤ 520) :
    checked dst (unpack hi lo offset).2 v = (prepare hi lo offset v.length >>= finish dst v) := by
  let a := (unpack hi lo offset).2
  change checked dst a v = _
  unfold checked prepare
  simp only [bind_assoc,pure_bind]
  rw [packedCharge_eq _ _ _ _ small]
  by_cases ok : a.fits v.length
  · rw [if_pos ok,finish,output_eq _ ok _ (by simp)]
    simp only [ReleaseMachine.digitsOut,guard,↓reduceIte,
      show ValueDigits.fits a.offset.toNat a.width.toNat a.count.toNat v.length = true from ok]
    rfl
  · rw [if_neg ok]
    simp only [ReleaseMachine.digitsOut,guard,↓reduceIte,
      show ¬ ValueDigits.fits a.offset.toNat a.width.toNat a.count.toNat v.length = true from ok]
    rfl

private def fillAndWrite (dst : Nat) (v : Bytes) (a : Args) : Action ctx (finish dst v a) :=
  bindAction (liftAction _) fun out => write dst out

end Digits

def digits (ord : Option Nat) (dst : Nat) : Action ctx (ReleaseMachine.digits true ord dst) := by
  unfold ReleaseMachine.digits
  normalizeOpcode
  apply bindAction codeByte
  intro hi
  apply bindAction codeByte
  intro lo
  apply bindAction codeByte
  intro offset
  let fields := ReleaseDigitFields.decode hi lo
  let args : DigitProgram.Args := ⟨offset,fields.width,fields.count.toUInt8⟩
  have count : args.count.toNat = fields.count := by
    have small : fields.count ≤ 64 := (ReleaseDigitFields.bounds hi lo).2.2.1
    exact UInt8.toNat_ofNat_of_lt' (by change fields.count < 256; omega)
  have small : Bounded (select (ctx := ctx) ord fields.source).load := by
    intro m t v hit
    have ok := (select ord fields.source).load.correct m
    rw [hit,Option.map_some] at ok
    exact source_value_size _ ok.symm
  have act := (select ord fields.source).consume small (Digits.beforeLoop hi lo offset)
    (Digits.fillAndWrite dst) (Digits.checked_eq dst hi lo offset)
  rw [DigitProgram.unpack_eq] at act
  unfold Digits.checked at act
  rw [count] at act
  exact act

end RegScript.CSource.Physical
