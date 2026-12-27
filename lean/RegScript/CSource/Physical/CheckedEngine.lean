import RegScript.CSource.Batch.Defined
import RegScript.CSource.Physical.ReadDefined
import RegScript.CSource.Physical.BankDefined
import RegScript.CSourceReleaseVerifier

namespace RegScript.CSource.Physical
open ResidentRegisters

variable {ctx : Invocation}

/-- A failed selection rejects. Once selected, an invalid payload
would fault even if the instruction later rejected. -/
def Source.checkedLoad {spec : ReleaseMachine.Op Bytes} (a : Source ctx spec) (m : Machine ctx) :
    Option (Option (Bytes × Machine ctx)) :=
  match a.run m with
  | none => some none
  | some (x,t) => (checkedValue t x).map fun v => some (v,t)

theorem Source.load_defined {spec : ReleaseMachine.Op Bytes} (a : Source ctx spec) (m : Machine ctx) :
    a.checkedLoad m = some (a.load.run m) := by
  simp only [Source.checkedLoad,Source.load]
  cases h : a.run m with
  | none => rfl
  | some out =>
    obtain ⟨x,t⟩ := out
    simp only [value_defined t (a.live m x t h)]
    rfl

/-- Reuse the imported destination decoder. OptionT failure is a bad
destination or length. A missing outer result is a failed memory check.
The named branch calls the existing proof-backed write_cell. -/
def checkedWrite (dst : Nat) (v : Bytes) (m : Machine ctx) : Option (Option (Machine ctx)) :=
  (MemoryServices.destination (m := OptionT Option) dst v.length
    (fun id ow => OptionT.mk ((m.checkedPushInput id ow (.buffer v) (v := v) rfl).map
      (·.map Prod.snd)))
    (fun named size => pure {m with
      cells := m.cells.computed ctx.backing ctx.bankBytes m.table.arena ⟨dst,named⟩ v size})).run

theorem write_defined (dst : Nat) (v : Bytes) (m : Machine ctx) :
    checkedWrite dst v m = some (((write dst v).run m).map Prod.snd) := by
  simp only [checkedWrite,write,Machine.forward,MemoryServices.destination,
    RestrictedC.WriteProgram.eval]
  split
  · exact congrArg (Option.map (fun o => o.map Prod.snd))
      (m.pushInput_defined _ _ (.buffer v) (v := v) rfl)
  · by_cases bad : dst ≥ 15 ∨ v.length > 520
    · have bad' : dst ≥ 15 ∨ (ValueInput.buffer v).length > 520 := bad
      simp only [dif_pos bad,dif_pos bad']
      rfl
    · have good : ¬(dst ≥ 15 ∨ (ValueInput.buffer v).length > 520) := bad
      simp only [dif_neg bad,dif_neg good]
      rfl

/-- The proof is required at the point of use. In particular the
outer option cannot be flattened into an instruction rejection. -/
private def requireResult {α : Type} (checked : Option α) {out : α} (ok : checked = some out) : α :=
  checked.get (by rw [ok]; rfl)

private theorem requireResult_eq {α : Type} (checked : Option α) {out : α} (ok : checked = some out) :
    requireResult checked ok = out := by
  subst checked
  rfl

def checkedEngine : PhysicalBody.Engine := fun d host =>
  {engine d host with
    source := fun ords sel m => requireResult _ ((select ords.head? sel).load_defined m)
    write := fun dst v m => requireResult _ (write_defined dst v m)
    peek := fun id age m => requireResult _ (peek_defined m id age)
    move := fun sel n m => requireResult _ (BatchCursor.move_defined sel n m)}

theorem checkedEngine_eq : @checkedEngine = @engine := by
  funext ctx d host
  simp only [checkedEngine,requireResult_eq]
  rfl

end RegScript.CSource.Physical
