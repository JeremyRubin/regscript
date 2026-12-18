import RegScript.Header

namespace RegScript.ReleaseBatch

abbrev Bytes := List UInt8
private abbrev Read (α : Type) := Bytes → Option (α × Bytes)

/-- Little-endian canonical uint32, consumed from a program cursor. -/
def readDigits : Nat → Bytes → Option (Nat × Bytes)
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

theorem digits_suffix {fuel : Nat} {wire rest : Bytes} {v : Nat}
    (ok : readDigits fuel wire = some (v, rest)) : rest <:+ wire := by
  induction fuel generalizing wire rest v with
  | zero => contradiction
  | succ fuel ih =>
    cases wire with
    | nil => contradiction
    | cons b bs =>
      simp only [readDigits] at ok
      split at ok
      · cases ok; simp
      · cases h : readDigits fuel bs with
        | none => simp [h] at ok
        | some pair =>
          obtain ⟨m, suffix⟩ := pair
          by_cases nonzero : 0 < m
          · simp [h, guard, nonzero] at ok
            obtain ⟨_, rfl⟩ := ok
            exact (ih h).trans (List.suffix_cons b bs)
          · simp [h, guard, nonzero, failure] at ok

theorem u32_suffix {wire rest : Bytes} {n : Nat} (ok : u32 wire = some (n, rest)) :
    rest <:+ wire := by
  unfold u32 at ok
  cases h : readDigits 5 wire with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨m, after⟩ := pair
    by_cases inRange : m < 2^32
    · simp [h, Option.filter_some, inRange] at ok
      obtain ⟨_, rfl⟩ := ok
      exact digits_suffix h
    · simp [h, Option.filter_some, inRange] at ok

private theorem take_suffix {n : Nat} {wire field rest : Bytes}
    (ok : take n wire = some (field, rest)) : rest <:+ wire := by
  unfold take at ok
  split at ok <;> cases ok
  exact List.drop_suffix _ _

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

def readArg (cursors : Nat) : Bytes → optParam (Read Nat) u32 → Option (Arg × Bytes)
  | [], _ => none
  | source::tail, readU32 => do
    guard (source.toNat ≤ cursors)
    let (argument, rest) ← readU32 tail
    if source = 0 then
      guard (argument ≤ 520)
      let (value, rest) ← take argument rest
      return (.literal value, rest)
    return (.fromBank (source.toNat-1) argument, rest)

private def arguments (cursors : Nat) : Nat → Bytes → optParam (Read Nat) u32 → Option (List Arg × Bytes)
  | 0, bs, _ => some ([], bs)
  | n+1, bs, readU32 => do
    let (arg, rest) ← readArg cursors bs readU32
    let (tail, rest) ← arguments cursors n rest readU32
    return (arg :: tail, rest)

def record (arities : Bytes) (cursors : Nat) (bs : Bytes) (readU32 : Read Nat := u32) : Option (Call × Bytes) := do
  let (id, bs) ← readU32 bs
  let count ← arities[id]?
  let (args, rest) ← arguments cursors count.toNat bs readU32
  return (⟨id, args⟩, rest)

def records (arities : Bytes) (cursors : Nat) : Nat → Bytes → optParam (Read Nat) u32 → Option (List Call)
  | _, [], _ => some []
  | 0, _::_, _ => none
  | fuel+1, b::bs, readU32 => do
    let (call, rest) ← record arities cursors (b::bs) readU32
    return call :: (← records arities cursors fuel rest readU32)

structure Raw where
  visits : Nat
  arities : Bytes
  banks : Bytes
  payload : Bytes
deriving Repr

/-- All three bounded spans share the enclosing instruction cursor. -/
def readRaw (routines : Nat) : Bytes → optParam (Read Nat) u32 → Option (Raw × Bytes)
  | [], _ => none
  | last::rest, readU32 => do
    let (size, rest) ← readU32 rest
    guard (size > 0)
    let (arities, rest) ← take routines rest
    let (cursors, rest) ← readU32 rest
    guard (cursors ≤ 255)
    let (ids, rest) ← take cursors rest
    let (payload, rest) ← take size rest
    return (⟨last.toNat+1, arities, ids, payload⟩, rest)

def Raw.decode (raw : Raw) (banks free : Nat) (readU32 : Read Nat := u32) : Option Batch := do
  guard (4*raw.banks.length ≤ free)
  guard (raw.arities.all (fun b => b.toNat ≤ 15))
  guard (raw.banks.all (fun b => b.toNat < banks))
  let schedule ← records raw.arities raw.banks.length raw.payload.length raw.payload readU32
  return ⟨raw.visits, raw.banks, raw.arities, schedule⟩

def read (routines banks free : Nat) (bs : Bytes) (readU32 : Read Nat := u32) : Option (Batch × Bytes) := do
  let (raw, rest) ← readRaw routines bs readU32
  return (← raw.decode banks free readU32, rest)

/-- The full batch metadata and payload occupy one contiguous prefix. -/
theorem read_suffix {routines banks free : Nat} {wire rest : Bytes} {b : Batch}
    (ok : read routines banks free wire = some (b, rest)) : rest <:+ wire := by
  unfold read at ok
  cases raw : readRaw routines wire with
  | none => simp [raw] at ok
  | some pair =>
    obtain ⟨frame, tail⟩ := pair
    simp [raw, Option.bind_eq_some_iff] at ok
    obtain ⟨_, _, _, rfl⟩ := ok
    cases wire with
    | nil => contradiction
    | cons last bs =>
      simp only [readRaw, bind, pure, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq,
        Prod.mk.injEq] at raw
      obtain ⟨size, b1, h1, _, _, _, b2, h2, count, b3, h3, _, _, _, b4, h4,
        _, b5, h5, _, rfl⟩ := raw
      exact (take_suffix h5).trans ((take_suffix h4).trans
        ((u32_suffix h3).trans ((take_suffix h2).trans ((u32_suffix h1).trans (List.suffix_cons last bs)))))

/-- An admitted BATCH visits at least one record. Even a zero-arity
routine consumes its routine ID from the positive-length payload. -/
theorem read_nonempty {routines banks free : Nat} {wire rest : Bytes} {b : Batch}
    (ok : read routines banks free wire=some (b,rest)) : 0<b.visits ∧ b.records≠[] := by
  unfold read at ok
  cases got : readRaw routines wire with
  | none => simp [got] at ok
  | some pair =>
    obtain ⟨raw,tail⟩ := pair
    have spans : 0<raw.visits ∧ raw.payload≠[] := by
      cases wire with
      | nil => contradiction
      | cons last bs =>
        simp only [readRaw,bind,pure,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at got
        obtain ⟨size,_,_,one,positive,_,_,_,_,_,_,_,_,_,_,field,suffix,remaining,end_,rfl,_⟩ := got
        have valid : 0<size := by unfold guard at positive;split at positive <;> first | assumption | contradiction
        refine ⟨Nat.zero_lt_succ _,?_⟩
        simp only [take] at end_
        split at end_ <;> first | contradiction | skip
        cases end_
        intro empty
        have nothing := congrArg List.length empty
        simp only [List.length_take,List.length_nil] at nothing
        omega
    simp only [got,bind,Option.bind_some,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨x,checked,rfl,_⟩ := ok
    simp only [Raw.decode,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at checked
    obtain ⟨_,_,_,_,_,_,schedule,read,rfl⟩ := checked
    refine ⟨spans.1,?_⟩
    cases eq : raw.payload with
    | nil => exact False.elim (spans.2 eq)
    | cons v vs =>
      simp only [eq,List.length_cons,records,bind,Option.bind_eq_some_iff,Prod.exists,pure,Option.some.injEq] at read
      obtain ⟨_,_,_,_,_,rfl⟩ := read
      simp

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
theorem u32_native (bs : Bytes) : (u32 bs).map asFin = Header.nativeU32 (bs.map UInt8.toFin) := by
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

def load (e : Effects σ) (banks : Bytes) (dest : Nat) (ages : List Nat)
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

def loadArgs (e : Effects σ) (banks : Bytes) :
    List Arg → Nat → List Nat → σ → Option (List Nat × σ)
  | [], _, ages, st => some (ages, st)
  | a::rest, dest, ages, st => do
    let (ages, st) ← load e banks dest ages st a
    loadArgs e banks rest (dest+1) ages st

def invoke (e : Effects σ) (banks : Bytes) (ordinal : Nat) (call : Call)
    (ages : List Nat) (st : σ) : Option (List Nat × σ) := do
  let charged ← e.debit 1 st
  let (ages, st) ← loadArgs e banks call.arguments 0 ages (e.dispatch charged)
  return (ages, ← e.call call.id ordinal st)

/-- Execute the decoded record vector once, charging and calling in order. -/
def visit (e : Effects σ) (banks : Bytes) (ordinal : Nat)
    (calls : List Call) (ages : List Nat) (st : σ) : Option σ := do
  match calls with
  | [] => return st
  | call::tail =>
    let (ages, st) ← invoke e banks ordinal call ages st
    visit e banks ordinal tail ages st

/-- The native argument loop reads each operand, writes its register and
advances its bank cursor before decoding the next operand. -/
def wireArgs (e : Effects σ) (banks : Bytes) :
    Nat → Nat → Bytes → List Nat → σ → Option (Bytes × List Nat × σ)
  | 0, _, wire, ages, st => some (wire, ages, st)
  | count+1, dest, wire, ages, st => do
    let (a, rest) ← readArg banks.length wire
    let (ages, st) ← load e banks dest ages st a
    wireArgs e banks count (dest+1) rest ages st

private theorem wireArgs_eq (e : Effects σ) (banks : Bytes) (count dest : Nat)
    (wire suffix : Bytes) (args : List Arg) (ages : List Nat) (st : σ)
    (parsed : arguments banks.length count wire = some (args, suffix)) :
    wireArgs e banks count dest wire ages st =
      (loadArgs e banks args dest ages st).map (fun p => (suffix, p)) := by
  induction count generalizing dest wire args ages st with
  | zero =>
    simp [arguments] at parsed
    obtain ⟨rfl, rfl⟩ := parsed
    rfl
  | succ count ih =>
    simp only [arguments] at parsed
    cases ra : readArg banks.length wire with
    | none => simp [ra] at parsed
    | some pair =>
      obtain ⟨a, rest⟩ := pair
      simp only [ra, bind, Option.bind_some] at parsed
      cases rs : arguments banks.length count rest with
      | none => simp [rs] at parsed
      | some pair =>
        obtain ⟨tail, fin⟩ := pair
        simp [rs] at parsed
        obtain ⟨rfl, rfl⟩ := parsed
        simp only [wireArgs, ra, bind, Option.bind_some, loadArgs]
        cases op : load e banks dest ages st a with
        | none => rfl
        | some p => exact ih _ _ _ _ _ rs

/-- Native execution streams bytes on every visit. Record dispatch occurs
before the first argument write, even for a zero-arity routine. -/
def wireVisit (e : Effects σ) (arities banks : Bytes) (ordinal : Nat) :
    Nat → Bytes → List Nat → σ → Option σ
  | _, [], _, st => some st
  | 0, _::_, _, _ => none
  | fuel+1, b::bs, ages, st => do
    let (id, rest) ← u32 (b::bs)
    let count ← arities[id]?
    let charged ← e.debit 1 st
    let (next, ages, st) ← wireArgs e banks count.toNat 0 rest ages (e.dispatch charged)
    let st ← e.call id ordinal st
    wireVisit e arities banks ordinal fuel next ages st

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
      simp only [records, record] at parsed
      cases idVal : u32 (b::bs) with
      | none => simp [idVal] at parsed
      | some pair =>
        obtain ⟨id, rest⟩ := pair
        cases ar : arities[id]? with
        | none => simp [idVal, ar] at parsed
        | some count =>
          cases aa : arguments banks.length count.toNat rest with
          | none => simp [idVal, ar, aa] at parsed
          | some pair =>
            obtain ⟨args, next⟩ := pair
            cases tail : records arities banks.length fuel next with
            | none => simp [idVal, ar, aa, tail] at parsed
            | some cs =>
              simp [idVal, ar, aa, tail] at parsed
              subst calls
              simp only [wireVisit, idVal, ar, visit, invoke, bind, Option.bind_some]
              cases d : e.debit 1 st with
              | none => rfl
              | some charged =>
                simp only [Option.bind_some, wireArgs_eq e _ _ _ _ _ _ _ _ aa]
                cases v : loadArgs e banks args 0 ages (e.dispatch charged) with
                | none => rfl
                | some p =>
                  cases c : e.call id ordinal p.2 with
                  | none => simp [c]
                  | some st' => simpa [c] using ih _ _ p.1 st' tail

def execute (e : Effects σ) (b : Batch) (st : σ) : Option σ := do
  let start ← e.debit ((b.arities.length+b.banks.length+7)/8) st
  (List.range b.visits).foldlM (fun state ordinal => do
    let reset ← e.debit ((4*b.banks.length+7)/8) state
    visit e b.banks ordinal b.records (List.replicate b.banks.length 0) reset) start

/-- A routine that forbids nested calls rejects every admitted BATCH,
including failures before the first invocation. -/
theorem disabled (e : Effects σ) (b : Batch) (st : σ) (used : 0<b.visits ∧ b.records≠[])
    (off : ∀ id ord s,e.call id ord s=none) : execute e b st=none := by
  have firstRecord (banks : Bytes) (ord : Nat) (r : Call) (rs : List Call) (ages : List Nat) (t : σ) :
      visit e banks ord (r::rs) ages t=none := by
    simp only [visit,invoke,off,bind,Option.bind_none]
    cases e.debit 1 t with
    | none => rfl
    | some paid =>
      simp only [Option.bind_some]
      cases loadArgs e banks r.arguments 0 ages (e.dispatch paid) <;> rfl
  obtain ⟨visits,banks,arity,calls⟩ := b
  cases visits with
  | zero => exact False.elim (Nat.not_lt_zero _ used.1)
  | succ visits =>
    cases calls with
    | nil => exact False.elim (used.2 rfl)
    | cons r rs =>
      simp only [execute,List.range_succ_eq_map,List.foldlM_cons,bind]
      cases e.debit ((arity.length+banks.length+7)/8) st with
      | none => rfl
      | some charged =>
        simp only [Option.bind_some]
        cases e.debit ((4*banks.length+7)/8) charged <;> simp [firstRecord]

/-- The streaming implementation repeats the raw payload and zeros its
cursor array before each ordinal, including the first. -/
def replay (e : Effects σ) (arities banks wire : Bytes) (visits : Nat) (s : σ) : Option σ := do
  let start ← e.debit ((arities.length+banks.length+7)/8) s
  (List.range visits).foldlM (fun state ordinal => do
    let reset ← e.debit ((4*banks.length+7)/8) state
    wireVisit e arities banks ordinal wire.length wire (List.replicate banks.length 0) reset) start

/-- All BATCH charges, dispatches, ordinals, register writes and callee effects
agree for a preflighted payload, including failure partway through any visit. -/
theorem replay_eq (e : Effects σ) (b : Batch) (wire : Bytes) (s : σ)
    (parsed : records b.arities b.banks.length wire.length wire = some b.records) :
    replay e b.arities b.banks wire b.visits s = execute e b s := by
  unfold replay execute
  simp only [visit_eq e _ _ _ _ _ _ _ _ parsed]

end RegScript.ReleaseBatch
