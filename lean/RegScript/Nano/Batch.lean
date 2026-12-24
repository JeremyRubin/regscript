import RegScript.Nano.Arithmetic
import RegScript.Nano.Bank
import RegScript.ReleaseBatch

namespace RegScript.NanoBase.Batch

open Arithmetic ReleaseBatch

/-- Cursor movement changes the machine state before the source read.
The same machine state survives calls and subsequent argument lists. -/
private def load (e : Effects σ) (banks : Bytes) (dest : Nat)
    (st : σ) (a : Arg) : Option σ := do
  let (value, st) : Bytes × σ ← match a with
    | .literal value => some (value, st)
    | .fromBank selector n => do
      let b ← Bank.indexed banks ((sub selector 1) >>> 1)
      let (age, st) ← e.move selector n st
      let value ← e.peek b.toNat age st
      pure (value, st)
  let charged ← e.debit (add 1 ((add value.length 7) >>> 3)) st
  e.write dest value charged

private theorem load_eq (e : Effects σ) (banks : Bytes) (dest : Nat)
    (s : σ) (a : Arg) : load e banks dest s a = ReleaseBatch.load e banks dest s a := by
  cases a <;> simp [load, ReleaseBatch.load, Bank.indexed_eq, Nat.shiftRight_eq_div_pow]

def args (e : Effects σ) (banks : Bytes) : List Arg → Nat → σ → Option σ
  | [], _, s => some s
  | a::rest, dest, s => do
    let s ← load e banks dest s a
    args e banks rest (add dest 1) s

theorem args_eq (e : Effects σ) (banks : Bytes) (as : List Arg) (dest : Nat)
    (s : σ) : args e banks as dest s = loadArgs e banks as dest s := by
  induction as generalizing dest s with
  | nil => rfl
  | cons a rest ih => simp only [args,loadArgs,load_eq,add_eq,ih]

private def invokeCall (e : Effects σ) (banks : Bytes) (c : Call) (s : σ) := do
  let charged ← e.debit 1 s
  let s ← args e banks c.arguments 0 (e.dispatch charged)
  e.call c.id s

private theorem invokeCall_eq (e : Effects σ) (banks : Bytes) (c : Call) (s : σ) :
    invokeCall e banks c s = invoke e banks c s := by
  simp only [invokeCall,invoke,args_eq]

private def visitCalls (e : Effects σ) (banks : Bytes) : List Call → σ → Option σ
  | [], s => some s
  | c::rest, s => do
    let s ← invokeCall e banks c s
    visitCalls e banks rest s

private theorem visitCalls_eq (e : Effects σ) (banks : Bytes) (cs : List Call)
    (s : σ) : visitCalls e banks cs s = visit e banks cs s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c rest ih => simp only [visitCalls,visit,invokeCall_eq,ih]

def execute (e : Effects σ) (b : ReleaseBatch.Batch) (s : σ) : Option σ :=
  visitCalls e b.banks b.records s

theorem execute_eq (e : Effects σ) (b : ReleaseBatch.Batch) (s : σ) :
    execute e b s = ReleaseBatch.execute e b s :=
  visitCalls_eq ..

end RegScript.NanoBase.Batch
