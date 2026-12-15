import RegScript.Header

namespace RegScript.ReleaseBatch

abbrev Bytes := List UInt8
private abbrev Read (α : Type) := Bytes → Option (α × Bytes)

/-- Little-endian canonical uint32, consumed from a program cursor. -/
private def readDigits : Nat → Bytes → Option (Nat × Bytes)
  | 0, _ | _, [] => none
  | fuel+1, b::bs => do
    if b.toNat < 128 then return (b.toNat, bs)
    let (high, rest) ← readDigits fuel bs
    guard (high > 0)
    return (b.toNat - 128 + 128*high, rest)

def u32 (bs : Bytes) : Option (Nat × Bytes) :=
  (readDigits 5 bs).filter (fun (n,_) => n < 2^32)

private def take (n : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

inductive Arg where
  | literal (value : Bytes)
  | fromBank (cursor : Nat) (encodedDelta : Nat)
deriving DecidableEq, Repr

structure Call where
  id : Nat
  arguments : List Arg
deriving DecidableEq, Repr

structure Batch where
  visits : Nat
  banks : Bytes
  arities : Bytes
  records : List Call
deriving DecidableEq, Repr

private def readArg (cursors : Nat) : Read Arg
  | [] => none
  | source::tail => do
    guard (source.toNat ≤ cursors)
    let (argument, rest) ← u32 tail
    if source = 0 then
      guard (argument ≤ 520)
      let (value, rest) ← take argument rest
      return (.literal value, rest)
    return (.fromBank (source.toNat-1) argument, rest)

private def arguments (cursors : Nat) : Nat → Read (List Arg)
  | 0, bs => some ([], bs)
  | n+1, bs => do
    let (arg, rest) ← readArg cursors bs
    let (tail, rest) ← arguments cursors n rest
    return (arg :: tail, rest)

def record (arities : Bytes) (cursors : Nat) (bs : Bytes) : Option (Call × Bytes) := do
  let (id, bs) ← u32 bs
  let count ← arities[id]?
  let (args, rest) ← arguments cursors count.toNat bs
  return (⟨id, args⟩, rest)

private def records (arities : Bytes) (cursors : Nat) : Nat → Bytes → Option (List Call)
  | _, [] => some []
  | 0, _::_ => none
  | fuel+1, b::bs => do
    let (call, rest) ← record arities cursors (b::bs)
    return call :: (← records arities cursors fuel rest)

def read (routines banks free : Nat) : Read Batch
  | [] => none
  | last::rest => do
    let (size, rest) ← u32 rest
    guard (size > 0)
    let (arities, rest) ← take routines rest
    let (cursors, rest) ← u32 rest
    guard (cursors ≤ 255)
    let (ids, rest) ← take cursors rest
    let (payload, rest) ← take size rest
    guard (4*cursors ≤ free)
    guard (arities.all (fun b => b.toNat ≤ 15))
    guard (ids.all (fun b => b.toNat < banks))
    let schedule ← records arities cursors payload.length payload
    return (⟨last.toNat+1, ids, arities, schedule⟩, rest)

private def asFin (p : Nat × Bytes) := (p.1, p.2.map UInt8.toFin)

private theorem digits_eq (fuel : Nat) (bs : Bytes) :
    (readDigits fuel bs).map asFin = Compute.readUleb fuel (bs.map UInt8.toFin) := by
  induction fuel generalizing bs with
  | zero => rfl
  | succ fuel ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [readDigits, List.map_cons, Compute.readUleb]
      by_cases small : b.toNat < 128
      · simp [small,asFin]
      · have h : ¬ b.toFin.val < 128 := small
        rw [if_neg small, if_neg h, ← ih]
        cases p : readDigits fuel bs with
        | none => rfl
        | some pair =>
          obtain ⟨high, suffix⟩ := pair
          cases high <;> simp [guard,asFin]

/-- Batch length, cursor, argument and routine-ID field reads have exactly
the same failure or the same unread suffix as the production ULEB32 loop. -/
theorem u32_native (bs : Bytes) : (u32 bs).map asFin = cUleb32! (bs.map UInt8.toFin) := by
  rw [Header.read_u32_eq]
  unfold u32 Header.readU32
  rw [← digits_eq]
  cases r : readDigits 5 bs with
  | none => rfl
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    by_cases h : n < 2^32 <;> simp [asFin,h,Option.filter_some]

/-- Zigzag conversion uses an explicitly widened intermediate. The result
may be negative and is checked against the bank's live logical indices. -/
def delta (n : Nat) : Int :=
  if n%2 = 0 then ((n/2 : Nat) : Int) else - ((n/2 : Nat) : Int) - 1

def nextAge (previous n : Nat) : Int := (previous : Int) + delta n

theorem age_fits_int64 {previous n : Nat} (hp : previous < 2^32) (hn : n < 2^32) :
    -(2^63 : Int) ≤ nextAge previous n ∧ nextAge previous n < 2^63 := by
  unfold nextAge delta
  have half : 0 ≤ (↑(n / 2) : Int) ∧ (↑(n / 2) : Int) < 2^32 := by omega
  split <;> omega

structure Effects (σ : Type) where
  debit : Nat → σ → Option σ
  peek : Nat → Nat → σ → Option Bytes
  write : Nat → Bytes → σ → Option σ
  dispatch : σ → σ
  call : Nat → Nat → σ → Option σ

private def load (e : Effects σ) (banks : Bytes) (dest : Nat) (ages : List Nat)
    (st : σ) (a : Arg) : Option (List Nat × σ) := do
  let (value, cursors) : Bytes × List Nat ← match a with
    | .literal value => some (value, ages)
    | .fromBank slot n => do
      let b ← banks[slot]?
      let old ← ages[slot]?
      let age := nextAge old n
      guard (0 ≤ age)
      let value ← e.peek b.toNat age.toNat st
      pure (value, ages.set slot age.toNat)
  let charged ← e.debit (1 + (value.length+7)/8) st
  return (cursors, ← e.write dest value charged)

private def loadArgs (e : Effects σ) (banks : Bytes) :
    List Arg → Nat → List Nat → σ → Option (List Nat × σ)
  | [], _, ages, st => some (ages, st)
  | a::rest, dest, ages, st => do
    let (ages, st) ← load e banks dest ages st a
    loadArgs e banks rest (dest+1) ages st

private def invoke (e : Effects σ) (banks : Bytes) (ordinal : Nat) (call : Call)
    (ages : List Nat) (st : σ) : Option (List Nat × σ) := do
  let charged ← e.debit 1 st
  let (ages, st) ← loadArgs e banks call.arguments 0 ages (e.dispatch charged)
  return (ages, ← e.call call.id ordinal st)

/-- Execute the decoded record vector once, charging and calling in order. -/
private def visit (e : Effects σ) (banks : Bytes) (ordinal : Nat)
    (calls : List Call) (ages : List Nat) (st : σ) : Option σ := do
  match calls with
  | [] => return st
  | call::tail =>
    let (ages, st) ← invoke e banks ordinal call ages st
    visit e banks ordinal tail ages st

/-- The native visit re-reads the actual bytes on every visit. -/
private def wireVisit (e : Effects σ) (arities banks : Bytes) (ordinal : Nat) :
    Nat → Bytes → List Nat → σ → Option σ
  | _, [], _, st => some st
  | 0, _::_, _, _ => none
  | fuel+1, b::bs, ages, st => do
    let (c, rest) ← record arities banks.length (b::bs)
    let (ages, st) ← invoke e banks ordinal c ages st
    wireVisit e arities banks ordinal fuel rest ages st

/-- Parsing the schedule once preserves every visit, including its exact
state or rejection with the supplied bank, budget and callee semantics. -/
private theorem visit_eq (e : Effects σ) (arities banks : Bytes) (ordinal fuel : Nat)
    (wire : Bytes) (calls : List Call) (ages : List Nat) (st : σ)
    (parsed : records arities banks.length fuel wire = some calls) :
    wireVisit e arities banks ordinal fuel wire ages st = visit e banks ordinal calls ages st := by
  induction fuel generalizing wire calls ages st with
  | zero => cases wire <;> simp [records] at parsed <;> subst_vars <;> rfl
  | succ fuel ih =>
    cases wire with
    | nil => simp [records] at parsed; subst_vars; rfl
    | cons b bs =>
      simp only [records] at parsed
      cases rd : record arities banks.length (b::bs) with
      | none => simp [rd] at parsed
      | some pair =>
        obtain ⟨c, rest⟩ := pair
        simp only [rd] at parsed
        cases rr : records arities banks.length fuel rest with
        | none => simp [rr] at parsed
        | some cs =>
          simp [rr] at parsed
          subst calls
          simp only [wireVisit, rd, visit, bind, Option.bind_some]
          cases a : invoke e banks ordinal c ages st with
          | none => rfl
          | some pair => exact ih _ _ pair.1 pair.2 rr

def execute (e : Effects σ) (b : Batch) (st : σ) : Option σ := do
  let start ← e.debit ((b.arities.length+b.banks.length+7)/8) st
  (List.range b.visits).foldlM (fun state ordinal => do
    let reset ← e.debit ((4*b.banks.length+7)/8) state
    visit e b.banks ordinal b.records (List.replicate b.banks.length 0) reset) start

end RegScript.ReleaseBatch
