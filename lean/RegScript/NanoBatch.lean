import RegScript.Nano.Arithmetic
import RegScript.Nano.Bank
import RegScript.ReleaseBatch

namespace RegScript.NanoBase.Batch

open Arithmetic ReleaseBatch

private def age (old encoded : Nat) : Int :=
  let half := encoded >>> 1
  let shift : Int := if encoded.testBit 0 then .negSucc half else .ofNat half
  addInt old shift

private theorem age_eq (old encoded : Nat) : age old encoded = nextAge old encoded := by
  rw [age, addInt_eq, nextAge, delta, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
  rcases Nat.mod_two_eq_zero_or_one encoded with h | h <;> simp [h] <;> omega

private def load (e : Effects σ) (banks : Bytes) (dest : Nat) (ages : List Nat)
    (st : σ) (a : Arg) : Option (List Nat × σ) := do
  let (value, cursors) : Bytes × List Nat ← match a with
    | .literal value => some (value, ages)
    | .fromBank slot n => do
      let b ← Bank.indexed banks slot
      let old ← Bank.indexed ages slot
      let age := age old n
      guard (0 ≤ age)
      let value ← e.peek b.toNat age.toNat st
      let cursors ← Bank.store ages slot age.toNat
      pure (value, cursors)
  let charged ← e.debit (add 1 ((add value.length 7) >>> 3)) st
  return (cursors, ← e.write dest value charged)

private theorem load_eq (e : Effects σ) (banks : Bytes) (dest : Nat) (ages : List Nat)
    (s : σ) (a : Arg) : load e banks dest ages s a = ReleaseBatch.load e banks dest ages s a := by
  unfold load ReleaseBatch.load
  cases a with
  | literal value => simp [Nat.shiftRight_eq_div_pow]
  | fromBank slot n =>
    by_cases present : slot < ages.length
    · simp [Bank.indexed_eq, Bank.store_eq, age_eq, present, Nat.shiftRight_eq_div_pow]
    · have no : ages[slot]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      simp [Bank.indexed_eq, no]

private def args (e : Effects σ) (banks : Bytes) : List Arg → Nat → List Nat → σ → Option (List Nat × σ)
  | [], _, ages, s => some (ages,s)
  | a::rest, dest, ages, s => do
    let (next,s) ← load e banks dest ages s a
    args e banks rest (add dest 1) next s

private theorem args_eq (e : Effects σ) (banks : Bytes) (as : List Arg) (dest : Nat) (ages : List Nat)
    (s : σ) : args e banks as dest ages s = loadArgs e banks as dest ages s := by
  induction as generalizing dest ages s with
  | nil => rfl
  | cons a rest ih => simp only [args,loadArgs,load_eq,add_eq,ih]

private def invokeCall (e : Effects σ) (banks : Bytes) (ord : Nat) (c : Call) (ages : List Nat) (s : σ) := do
  let charged ← e.debit 1 s
  let (ages,s) ← args e banks c.arguments 0 ages (e.dispatch charged)
  return (ages, ← e.call c.id ord s)

private theorem invokeCall_eq (e : Effects σ) (banks : Bytes) (ord : Nat) (c : Call) (ages : List Nat) (s : σ) :
    invokeCall e banks ord c ages s = invoke e banks ord c ages s := by
  simp only [invokeCall,invoke,args_eq]

private def visitCalls (e : Effects σ) (banks : Bytes) (ord : Nat) :
    List Call → List Nat → σ → Option σ
  | [], _, s => some s
  | c::rest, ages, s => do
    let (next,s) ← invokeCall e banks ord c ages s
    visitCalls e banks ord rest next s

private theorem visitCalls_eq (e : Effects σ) (banks : Bytes) (ord : Nat) (cs : List Call) (ages : List Nat)
    (s : σ) : visitCalls e banks ord cs ages s = visit e banks ord cs ages s := by
  induction cs generalizing ages s with
  | nil => rfl
  | cons c rest ih => simp only [visitCalls,visit,invokeCall_eq,ih]

def execute (e : Effects σ) (b : ReleaseBatch.Batch) (s : σ) : Option σ := do
  let start ← e.debit ((add (add b.arities.length b.banks.length) 7) >>> 3) s
  (List.range b.visits).foldlM (fun state ord => do
    let reset ← e.debit ((add (b.banks.length <<< 2) 7) >>> 3) state
    visitCalls e b.banks ord b.records (List.replicate b.banks.length 0) reset) start

theorem execute_eq (e : Effects σ) (b : ReleaseBatch.Batch) (s : σ) :
    execute e b s = ReleaseBatch.execute e b s := by
  simp only [execute,ReleaseBatch.execute,add_eq,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    show 2^2 = 4 by decide, Nat.mul_comm b.banks.length 4, visitCalls_eq]

end RegScript.NanoBase.Batch
