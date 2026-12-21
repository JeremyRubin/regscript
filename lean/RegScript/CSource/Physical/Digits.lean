import RegScript.CSource.Value.DigitLoop
import RegScript.CSource.Memory.OperandSize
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

private def load (m : Machine ctx) (x : ValueInput) : Option Bytes := do
  if let .pointer p n := x then
    let mem := m.cells.shared ctx.backing ctx.bankBytes m.table.arena
    guard (p.offset + n ≤ mem.capacity p.block)
  return m.value x

private theorem load_eq {m : Machine ctx} {x : ValueInput} (live : m.live x) :
    load m x = some (m.value x) := by
  cases x with
  | pointer p n =>
    have valid := (ValueInput.pointer_valid m.fits m.bound live).1
    change p.offset + n ≤
      (m.cells.shared ctx.backing ctx.bankBytes m.table.arena).capacity p.block at valid
    simp only [load,guard,if_pos valid]
    rfl
  | buffer _ | digest _ _ => rfl

private def fillAndWrite (dst : Nat) (v : Bytes) (a : Args) : Action ctx (finish dst v a) :=
  bindAction (liftAction _) fun out => write dst out

/-- Preserve the borrowed pointer across all reads and charging. A
failed read, range check or debit stops before the first field load. -/
private def action (ord : Option Nat) (dst : Nat) :
    Action ctx (ReleaseWords.operand (ReleaseMachine.effects ord) >>= checked dst) where
  run m := do
    let (x,t) ← (operandInput ord).run m
    let (a,u) ← (beforeLoop x.length).val.run t
    let v ← load u x
    (fillAndWrite dst v a).run u
  correct m := by
    change _ = (ReleaseWords.operand (ReleaseMachine.effects ord) (view m)).bind
      (fun (v,s) => checked dst v s)
    rw [← (operandInput ord).correct m]
    dsimp only [bind]
    cases first : (operandInput ord).run m with
    | none => rfl
    | some pair =>
      obtain ⟨x,t⟩ := pair
      have live := (operandInput ord).live m x t first
      have small : (t.value x).length ≤ 520 := by
        apply operand_size (ord := ord) (m := m) (t := t)
        simp only [operand,Source.load,first,Option.map_some]
      change _ = checked dst (t.value x) (view t)
      rw [checked_eq dst _ small,← ValueInput.names_length live]
      change _ = (prepare x.length (view t)).bind (fun (a,u) => finish dst (t.value x) a u)
      rw [← (beforeLoop x.length).val.correct t]
      dsimp only [Option.bind_some]
      cases paid : (beforeLoop x.length).val.run t with
      | none => rfl
      | some result =>
        obtain ⟨a,u⟩ := result
        obtain ⟨cells,slots⟩ := (beforeLoop x.length).property t a u paid
        obtain ⟨held,same⟩ := Machine.retained live cells slots
        simp only [Option.map_some,Option.bind_some,load_eq held,same]
        exact (fillAndWrite dst (t.value x) a).correct u

end Digits

def digits (ord : Option Nat) (dst : Nat) : Action ctx (ReleaseMachine.digits true ord dst) := by
  unfold ReleaseMachine.digits
  normalizeOpcode
  exact Digits.action ord dst

end RegScript.CSource.Physical
