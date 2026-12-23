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
  | fromBank (selector argument : Nat)
deriving DecidableEq, Repr

structure Call where
  id : Nat
  arguments : List Arg
deriving DecidableEq, Repr

structure Batch where
  banks : Bytes
  arities : Bytes
  records : List Call
deriving DecidableEq, Repr

def readArg (cursors : Nat) (bs : Bytes) (readU32 : Read Nat := u32) : Option (Arg × Bytes) := do
  let (selector, tail) ← readU32 bs
  let (argument, rest) ← readU32 tail
  if selector = 0 then
    guard (argument ≤ 520)
    let (value, rest) ← take argument rest
    return (.literal value, rest)
  guard (selector ≤ 2*cursors)
  return (.fromBank selector argument, rest)

def readArgs (cursors : Nat) : Nat → Bytes → optParam (Read Nat) u32 → Option (List Arg × Bytes)
  | 0, bs, _ => some ([], bs)
  | n+1, bs, readU32 => do
    let (arg, rest) ← readArg cursors bs readU32
    let (tail, rest) ← readArgs cursors n rest readU32
    return (arg :: tail, rest)

def record (arities : Bytes) (cursors : Nat) : Bytes → optParam (Read Nat) u32 → Option (Call × Bytes)
  | [], _ => none
  | id::bs, readU32 => do
    let count ← arities[id.toNat]?
    let (args, rest) ← readArgs cursors count.toNat bs readU32
    return (⟨id.toNat, args⟩, rest)

theorem arg_suffix (count : Nat) (bs t : Bytes) (a : Arg) (h : readArg count bs=some (a,t)) :
    t <:+ bs := by
  simp only [readArg,bind,Option.bind_eq_some_iff,Prod.exists] at h
  obtain ⟨selector,tail,hs,v,r,hv,h⟩ := h
  have suff := (u32_suffix hv).trans (u32_suffix hs)
  split at h <;> simp only [Option.bind_eq_some_iff,Prod.exists] at h
  · obtain ⟨_,_,value,_,taken,_,rfl⟩ := h
    change (if v≤r.length then some (r.take v,r.drop v) else none) = some (value,t) at taken
    split at taken <;> cases taken
    exact (List.drop_suffix _ _).trans suff
  · obtain ⟨_,_,_,rfl⟩ := h
    exact suff

theorem args_suffix (count k : Nat) (bs t : Bytes) (as : List Arg) (ok : readArgs count k bs=some (as,t)) :
    t <:+ bs := by
  induction k generalizing bs t as with
  | zero => cases ok; simp
  | succ k ih =>
    simp only [readArgs,bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨a,r,one,xs,rest,more,_,rfl⟩ := ok
    exact (ih r _ xs more).trans (arg_suffix count bs r a one)


theorem record_suffix {as : Bytes} {c : Nat} {bs t : Bytes} {x : Call}
    (h : record as c bs = some (x,t)) : t <:+ bs := by
  cases bs with
  | nil => contradiction
  | cons id bs =>
    simp only [record,bind,Option.bind_eq_some_iff,Prod.exists] at h
    obtain ⟨_,_,_,_,doneArgs,_,rfl⟩ := h
    exact (args_suffix _ _ _ _ _ doneArgs).trans (List.suffix_cons id bs)

/-- A structural marker is reported immediately after reading that record.
Its enclosing batch need not have a terminator. -/
inductive Result (α : Type) where
  | marker
  | parsed (value : α) (rest : Bytes)
deriving Repr

def prepend (c : Call) : Result (List Call) → Result (List Call)
  | .marker => .marker
  | .parsed calls rest => .parsed (c :: calls) rest

def records (arities : Bytes) (cursors : Nat) (marker : Nat → Bool) :
    Nat → Bytes → Option (Result (List Call))
  | _, [] | 0, _::_ => none
  | fuel+1, id::bs => do
    if id = 255 then return .parsed [] bs
    let (call, next) ← record arities cursors (id::bs)
    if marker call.id then return .marker
    return prepend call (← records arities cursors marker fuel next)

def finish (arities banks : Bytes) : Result (List Call) → Option (Result Batch)
  | .marker => some .marker
  | .parsed [] _ => none
  | .parsed (c::cs) rest => some (.parsed ⟨banks,arities,c::cs⟩ rest)

def read (arities banks : Bytes) (marker : Nat → Bool) (wire : Bytes) :
    Option (Result Batch) :=
  records arities banks.length marker wire.length wire >>= finish arities banks

theorem records_suffix {arities : Bytes} {cursors : Nat} {marker : Nat → Bool} {fuel : Nat}
    {wire rest : Bytes} {calls : List Call}
    (ok : records arities cursors marker fuel wire = some (.parsed calls rest)) : rest <:+ wire := by
  induction fuel generalizing wire calls with
  | zero => cases wire <;> contradiction
  | succ fuel ih =>
    cases wire with
    | nil => contradiction
    | cons id bs =>
      rw [records] at ok
      split at ok
      · cases ok; exact List.suffix_cons _ _
      simp only [bind,Option.bind_eq_some_iff,Prod.exists] at ok
      obtain ⟨call,next,got,h⟩ := ok
      split at h
      · cases h
      obtain ⟨parsed,read,hit⟩ := Option.bind_eq_some_iff.mp h
      cases parsed with
      | marker => cases hit
      | parsed cs suffix =>
        cases hit
        exact (ih read).trans (record_suffix got)

/-- One or more full records followed by ff consume a contiguous prefix. -/
theorem read_records {as banks wire rest : Bytes} {marker : Nat → Bool} {b : Batch}
    (ok : read as banks marker wire = some (.parsed b rest)) :
    b.arities = as ∧ b.banks = banks ∧ b.records ≠ [] ∧
    records as banks.length marker wire.length wire = some (.parsed b.records rest) := by
  obtain ⟨result,parsed,final⟩ := Option.bind_eq_some_iff.mp ok
  cases result with
  | marker => cases final
  | parsed calls suffix =>
    cases calls with
    | nil => contradiction
    | cons c cs =>
      cases final
      exact ⟨rfl,rfl,List.cons_ne_nil _ _,parsed⟩

theorem read_suffix {as banks wire rest : Bytes} {marker : Nat → Bool} {b : Batch}
    (ok : read as banks marker wire = some (.parsed b rest)) : rest <:+ wire :=
  records_suffix (read_records ok).2.2.2

theorem read_nonempty {as banks wire rest : Bytes} {marker : Nat → Bool} {b : Batch}
    (ok : read as banks marker wire = some (.parsed b rest)) : b.records ≠ [] :=
  (read_records ok).2.2.1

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

/-- Call selector and argument field reads have exactly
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
  move : Nat → Nat → σ → Option (Nat × σ)
  peek : Nat → Nat → σ → Option Bytes
  write : Nat → Bytes → σ → Option σ
  dispatch : σ → σ
  call : Nat → σ → Option σ

def load (e : Effects σ) (banks : Bytes) (dest : Nat) (st : σ) (a : Arg) : Option σ := do
  let (value, st) : Bytes × σ ← match a with
    | .literal value => some (value, st)
    | .fromBank selector n => do
      let b ← banks[(selector-1)/2]?
      let (age, st) ← e.move selector n st
      let value ← e.peek b.toNat age st
      pure (value, st)
  let charged ← e.debit (1 + (value.length+7)/8) st
  e.write dest value charged

def loadArgs (e : Effects σ) (banks : Bytes) : List Arg → Nat → σ → Option σ
  | [], _, st => some st
  | a::rest, dest, st => do
    let st ← load e banks dest st a
    loadArgs e banks rest (dest+1) st

def invoke (e : Effects σ) (banks : Bytes) (call : Call) (st : σ) : Option σ := do
  let charged ← e.debit 1 st
  let st ← loadArgs e banks call.arguments 0 (e.dispatch charged)
  e.call call.id st

/-- Execute the decoded record vector once, charging and calling in order. -/
def visit (e : Effects σ) (banks : Bytes)
    (calls : List Call) (st : σ) : Option σ := do
  match calls with
  | [] => return st
  | call::tail =>
    let st ← invoke e banks call st
    visit e banks tail st

/-- Each argument sees all prior cursor movements. A cursor operand
repositions before the bank read, then the value is written to its register. -/
def wireArgs (e : Effects σ) (banks : Bytes) : Nat → Nat → Bytes → σ → Option (Bytes × σ)
  | 0, _, wire, st => some (wire, st)
  | count+1, dest, wire, st => do
    let (a, rest) ← readArg banks.length wire
    let st ← load e banks dest st a
    wireArgs e banks count (dest+1) rest st

theorem wireArgs_eq (e : Effects σ) (banks : Bytes) (count dest : Nat)
    (wire suffix : Bytes) (args : List Arg) (st : σ)
    (parsed : readArgs banks.length count wire = some (args, suffix)) :
    wireArgs e banks count dest wire st =
      (loadArgs e banks args dest st).map (fun p => (suffix, p)) := by
  induction count generalizing dest wire args st with
  | zero =>
    simp [readArgs] at parsed
    obtain ⟨rfl, rfl⟩ := parsed
    rfl
  | succ count ih =>
    simp only [readArgs] at parsed
    cases ra : readArg banks.length wire with
    | none => simp [ra] at parsed
    | some pair =>
      obtain ⟨a, rest⟩ := pair
      simp only [ra, bind, Option.bind_some] at parsed
      cases rs : readArgs banks.length count rest with
      | none => simp [rs] at parsed
      | some pair =>
        obtain ⟨tail, fin⟩ := pair
        simp [rs] at parsed
        obtain ⟨rfl, rfl⟩ := parsed
        simp only [wireArgs, ra, bind, Option.bind_some, loadArgs]
        cases op : load e banks dest st a with
        | none => rfl
        | some p => exact ih _ _ _ _ rs

/-- A streaming replay stops at the first terminator in ID position. -/
def wireVisit (e : Effects σ) (arities banks : Bytes) :
    Nat → Bytes → σ → Option (σ × Bytes)
  | _, [], _ | 0, _::_, _ => none
  | fuel+1, id::bs, st => do
    if id = 255 then return (st,bs)
    let count ← arities[id.toNat]?
    let charged ← e.debit 1 st
    let (next, st) ← wireArgs e banks count.toNat 0 bs (e.dispatch charged)
    let st ← e.call id.toNat st
    wireVisit e arities banks fuel next st

theorem visit_eq (e : Effects σ) (arities banks : Bytes) (marker : Nat → Bool) (fuel : Nat)
    (wire rest : Bytes) (calls : List Call) (st : σ)
    (parsed : records arities banks.length marker fuel wire = some (.parsed calls rest)) :
    wireVisit e arities banks fuel wire st = (visit e banks calls st).map (·,rest) := by
  induction fuel generalizing wire calls st with
  | zero => cases wire <;> contradiction
  | succ fuel ih =>
    cases wire with
    | nil => contradiction
    | cons b bs =>
      rw [records] at parsed
      split at parsed
      · rename_i end_
        cases parsed
        rw [wireVisit, if_pos end_]
        rfl
      rename_i more
      simp only [record,bind,Option.bind_eq_some_iff,Prod.exists,pure,Option.some.injEq,
        Prod.mk.injEq] at parsed
      obtain ⟨_,_,⟨arity,ar,args,next,aa,rfl,rfl⟩,tail⟩ := parsed
      split at tail
      · cases tail
      obtain ⟨result,got,hit⟩ := Option.bind_eq_some_iff.mp tail
      cases result with
      | marker => cases hit
      | parsed cs suffix =>
        cases hit
        simp only [wireVisit, more, if_false, ar, visit, invoke, bind, Option.bind_some]
        cases d : e.debit 1 st with
        | none => rfl
        | some charged =>
          simp only [Option.bind_some, wireArgs_eq e _ _ _ _ _ _ _ aa]
          cases v : loadArgs e banks args 0 (e.dispatch charged) with
          | none => rfl
          | some p =>
            cases c : e.call b.toNat p with
            | none => simp [c]
            | some st' => simpa [c] using ih _ _ st' got

def execute (e : Effects σ) (b : Batch) (st : σ) : Option σ :=
  visit e b.banks b.records st

theorem disabled (e : Effects σ) (b : Batch) (st : σ) (used : b.records ≠ [])
    (off : ∀ id s,e.call id s=none) : execute e b st=none := by
  unfold execute
  cases cs : b.records with
  | nil => exact False.elim (used cs)
  | cons r rs =>
    simp only [visit,invoke,off,bind]
    cases e.debit 1 st with
    | none => rfl
    | some paid =>
      simp only [Option.bind_some]
      cases loadArgs e b.banks r.arguments 0 (e.dispatch paid) <;> rfl

def replay (e : Effects σ) (arities banks wire : Bytes) (s : σ) :=
  wireVisit e arities banks wire.length wire s

/-- An admitted batch replays with the same effects and unread suffix,
including failures in argument loads, debits and nested routine calls. -/
theorem replay_eq (e : Effects σ) (st : σ) {as banks wire rest : Bytes}
    {marker : Nat → Bool} {b : Batch} (ok : read as banks marker wire = some (.parsed b rest)) :
    replay e as banks wire st = (execute e b st).map (·,rest) := by
  obtain ⟨rfl,rfl,_,parsed⟩ := read_records ok
  exact visit_eq e _ _ _ _ _ _ _ _ parsed

end RegScript.ReleaseBatch
