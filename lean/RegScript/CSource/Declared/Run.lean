import RegScript.CSource.Declared.Return
import RegScript.CSourceVerifierEntry
import RegScript.CSource.Reserve.Single

namespace RegScript.CSource.Declared
open Witness.Check PooledEntry

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open ReleasePublic Public

/-- The imported call provides one stack-allocated input. Only a
single-element call can be interpreted with that backing. A failed
reservation is a C rejection before workspace finalization. -/
def fund (f : Funding) (auth : Auth) (s : Locals) : Option (Option UInt32) := do
  if ← test s auth f.pooled then
    return some (← number s f.balance).toUInt32
  else
    let block ← number s f.block
    let physical ← number s f.physical
    guard ((← number s f.count) = 1)
    Reserve.single block.toUInt32 physical s.code

/-- A short-circuited debit skips the deque call but reaches the
epilogue. A failed reservation returns before either operation. -/
inductive Next where
  | returned (ok : Bool) (frame : Frame)
  | finish (rest : List Tree) (args : Parameters) (frame : Frame) (call : Option (Input × Receipt))

def Next.answer (body : ReceiptBody) (finish : Bool) : Next → Option (Bool × Receipt)
  | .returned ok frame => some (ok,frame.output.getD {})
  | .finish rest args frame call =>
    complete rest args frame finish (call.bind fun (e,r) => body e r)

/-- The debit uses the actual LP64 units expression. An unsuccessful
debit skips the right operand of && but still reaches the finalizer. -/
def invoke (call : Dispatch) (s : Locals) (stream : Buffer)
    (wire : Nat) (ticks : UInt32) : Option (Option (Input × Receipt)) := do
  let bytes ← number s call.bytes
  let divisor ← number s call.divisor
  guard (divisor ≠ 0)
  let (paid,w) ← Charge.debit (Charge.spanUnits .word64 bytes divisor) ⟨0,ticks⟩
  if !paid then return none
  let some code ← argument s call.program | none
  let e : Input := ⟨stream, code, (s.ticks.map fun _ => wire).getD code.length, s.control, s.annex⟩
  return some (e,{spent := w.spent, remaining := w.remaining})

/-- Continue after authentication, with the selected spans and
branch flag. The only unexecuted arm is the legacy driver. -/
def run (rest : List Tree) (auth : Auth)
    (items : List Bytes) (wire : Nat) (frame : Frame) (s : Locals) :
    Option Next := do
  let p ← decode rest
  let stream ← item items p.stream
  let _ ← test s auth p.routines
  guard (← test s auth p.declared)
  let some ticks ← fund p.fund auth s | return .returned false frame
  let call ← invoke p.invoke s stream wire ticks
  return .finish p.epilogue ⟨items.length,wire⟩ frame call

theorem funding_eq (auth : Auth) (s : Locals) :
    fund driver.fund auth s =
      (match s.ticks with
        | some n => some (some n)
        | none => Reserve.single Compute.blockLimit.toUInt32 s.physical s.code) := by
  have present : test s auth driver.fund.pooled = some s.ticks.isSome := by rfl
  have value : number s driver.fund.balance = s.ticks.map UInt32.toNat := by rfl
  rw [fund, present, value]
  cases s.ticks with
  | none => rfl
  | some n => simp

theorem invoke_eq (s : Locals) (stream : Buffer) (wire : Nat) (ticks : UInt32)
    (bounded : s.code.length ≤ Witness.maxWitness) :
    let e : Input := ⟨stream,s.code,(s.ticks.map fun _ => wire).getD s.code.length,s.control,s.annex⟩
    invoke driver.invoke s stream wire ticks =
      some ((atEntry s.code.length ticks).map (e,·)) := by
  have bytes : number s driver.invoke.bytes = some s.code.length := by rfl
  have div : number s driver.invoke.divisor = some 8 := by rfl
  have code : argument s driver.invoke.program = some (some s.code) := by rfl
  have amount : Charge.spanUnits .word64 s.code.length 8 =
      RestrictedC.unitsProgram.eval s.code.length RestrictedC.Verifier.Walk.entryRules.divisor := by
    rw [Charge.spanUnits_eq_bounded _ _ bounded]
    simp [VM.units, RestrictedC.Verifier.Walk.entryRules]
  simp only [invoke, bytes, div, code, bind, Option.bind_some, amount, atEntry, Charge.debit_eq]
  split <;> rfl

end RegScript.CSource.Declared
