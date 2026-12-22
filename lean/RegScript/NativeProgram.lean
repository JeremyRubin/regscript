import RegScript.NativeArithmetic
import RegScript.NativeStack
import RegScript.NativeEqual
import RegScript.NativeTimelock

namespace RegScript.Native.Resident
open VM Wire

private abbrev R (ctx : Context) (budget : UInt32) (s : Resident) (st : Machine) :=
  s.Valid ctx budget ∧ s.view = st

private abbrev Logical := Context → ExecFrame → Machine → Option Machine

/-- Compiling an instruction produces both its resident operation and a proof
of agreement for every related initial workspace, frame, context and budget. -/
structure Action (logical : Logical) where
  run : Context → ExecFrame → Resident → Option Resident
  correct : ∀ {ctx : Context} {budget : UInt32} {s : Resident} (f : ExecFrame),
    s.Valid ctx budget → Option.Rel (R ctx budget) (run ctx f s) (logical ctx f s.view)

private abbrev op (i : Instr) : Logical := fun ctx f => execInstr ctx f i
private abbrev seq (is : List Instr) : Logical := fun ctx f => execCode ctx f is

private theorem pay {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget) (n : Nat) :
    Option.Rel (R ctx budget) (s.debit n) (s.view.debit n) := by
  rw [← debit_view]
  cases result : s.debit n with
  | none => exact .none
  | some next => exact .some ⟨debit_valid h result, rfl⟩

private def digestAction (pc : Nat) (small : pc < 2^32) (header flag : UInt8) (family : header.toNat / 16 = 13) :
    Action (op (.op pc header [flag])) where
  run ctx _ s := (s.debit 1).bind fun p => p.sighash ctx pc header flag
  correct f h := by
    simp only [op, execInstr, family, Nat.reduceEqDiff, if_false]
    apply Refinement.bind_related (pay h 1)
    rintro p _ ⟨ok, rfl⟩
    exact sighash_body ok pc small f.ordinals.head? header flag family

private def timelockAction (pc : Nat) (sel : UInt8) (mode : CTimelock.Mode) :
    Action (op (.op pc 0xb0 [mode.op, sel])) where
  run ctx f s := s.timelock ctx f.ordinals.head? mode sel
  correct f h := timelock_step h f pc mode sel

private def atom? (pc : Nat) (header : UInt8) (args : Bytes) : Option (Action (op (.op pc header args))) :=
  if eq : header.toNat / 16 = 12 then
    some ⟨fun _ f s => (s.debit 1).bind fun p => p.verifyEqual f.ordinals.head? header args,
      fun f ok => verifyEqual_step ok f pc header args eq⟩
  else match args with
  | [byte] =>
    if h : header.toNat < 16 then
      some ⟨fun _ _ s => s.read header byte, fun f ok => read_step ok f pc header byte h⟩
    else if h : header.toNat / 16 = 13 then
      if small : pc < 2^32 then some (digestAction pc small header byte h) else none
    else if h : header.toNat / 16 = 11 then
      if k : byte = 0x1a then
        some ⟨fun _ _ s => (s.debit 1).bind fun p => p.fromAlt (header.toNat % 16),
          fun f ok => k ▸ fromAlt_step ok f pc header h⟩
      else none
    else none
  | [0x19, sel] =>
    if h : header = 0xb0 then
      some ⟨fun _ f s => (s.debit 1).bind fun p => p.toAlt f.ordinals.head? sel,
        fun f ok => h ▸ toAlt_step ok f pc sel⟩
    else none
  | [0x17, sel] =>
    if h : header.toNat / 16 = 11 then
      some ⟨fun _ f s => (s.debit 1).bind fun p => p.indexed f.ordinals.head? (header.toNat % 16) false sel,
        fun f ok => indexed_step ok f pc header sel false h⟩
    else none
  | [0x18, sel] =>
    if h : header.toNat / 16 = 11 then
      some ⟨fun _ f s => (s.debit 1).bind fun p => p.indexed f.ordinals.head? (header.toNat % 16) true sel,
        fun f ok => indexed_step ok f pc header sel true h⟩
    else none
  | [kind, sel] =>
    if h : header = 0xb0 then
      match kind with
      | 0x11 => some (h ▸ timelockAction pc sel .height)
      | 0x1c => some (h ▸ timelockAction pc sel .time)
      | 0x12 => some (h ▸ timelockAction pc sel .blocks)
      | 0x1d => some (h ▸ timelockAction pc sel .intervals)
      | _ => none
    else none
  | [kind, a, b] =>
    if h : header.toNat / 16 = 11 then
      if k : kind = 4 ∨ kind = 5 ∨ kind = 6 ∨ kind = 7 then
        some ⟨fun _ f s => (s.debit 1).bind fun p =>
          p.arithmetic f.ordinals.head? (header.toNat % 16) kind a b,
          fun f ok => arithmetic_step ok f pc header kind a b h k⟩
      else none
    else none
  | [0x20, high, a, b] =>
    if h : header.toNat / 16 = 11 then
      some ⟨fun _ f s => (s.debit 1).bind fun p => p.mul f.ordinals.head? (header.toNat % 16) high a b,
        fun f ok => mul_step ok f pc header high a b h⟩
    else none
  | _ => none

private def consAction (i : Instr) (rest : List Instr) (first : Action (op i))
    (tail : Action (seq rest)) : Action (seq (i :: rest)) where
  run ctx f s := (first.run ctx f s).bind (tail.run ctx f)
  correct f h := by
    simp only [seq, execCode]
    apply Refinement.bind_related (first.correct f h)
    rintro p _ ⟨ok, rfl⟩
    exact tail.correct f ok

private def branchAction (sel : UInt8) (yes no : List Instr) (ay : Action (seq yes)) (an : Action (seq no)) :
    Action (op (.branch sel yes no)) where
  run ctx f s := do
    let paid ← s.debit 1
    match ← paid.view.source f.ordinals.head? sel with
    | [1] => ay.run ctx f paid
    | [] => an.run ctx f paid
    | _ => none
  correct f h := by
    simp only [op, execInstr]
    apply Refinement.bind_related (pay h 1)
    rintro p _ ⟨ok, rfl⟩
    cases cond : p.view.source f.ordinals.head? sel with
    | none => exact .none
    | some v =>
      cases v with
      | nil => exact an.correct f ok
      | cons x xs =>
        cases xs with
        | cons => simp
        | nil =>
          by_cases one : x = 1
          · subst x; exact ay.correct f ok
          · simp [one]

private theorem visits {ctx : Context} {budget : UInt32} {body : List Instr}
    (action : Action (seq body)) (f : ExecFrame) (ids : List Nat) {s : Resident} (h : s.Valid ctx budget) :
    Option.Rel (R ctx budget)
      (ids.foldlM (fun p i => action.run ctx (f.enter i) p) s)
      (ids.foldlM (fun p i => execCode ctx (f.enter i) body p) s.view) := by
  induction ids generalizing s with
  | nil => exact .some ⟨h,rfl⟩
  | cons i rest ih =>
    simp only [List.foldlM_cons]
    exact Refinement.bind_related (action.correct (f.enter i) h) (fun _ _ ⟨ok, eq⟩ => eq ▸ ih ok)

private def repeatAction (count : UInt8) (len : Nat) (body : List Instr) (action : Action (seq body)) :
    Action (op (.loop count len body)) where
  run ctx f s := do
    let p ← s.debit 1
    guard (len > 0)
    let ready ← p.debit (units len)
    (List.range (count.toNat + 1)).foldlM (fun v i => action.run ctx (f.enter i) v) ready
  correct f h := by
    simp only [op, execInstr]
    apply Refinement.bind_related (pay h 1)
    rintro p _ ⟨ok, rfl⟩
    by_cases allowed : len > 0
    · simp only [guard, allowed, if_true, pure, bind, Option.bind_some, repeatBody]
      exact Refinement.bind_related (pay ok (units len)) (fun _ _ ⟨ok', eq⟩ => eq ▸ visits action f _ ok')
    · simp [guard, allowed, failure]

mutual
  /-- Recognize a decoded program whose handlers have resident state proofs. -/
  def compileCode : (code : List Instr) → Option (Action (seq code))
    | [] => some ⟨fun _ _ => some, fun _ ok => .some ⟨ok, rfl⟩⟩
    | i :: tail => do return consAction i tail (← compileInstr i) (← compileCode tail)
  def compileInstr : (i : Instr) → Option (Action (op i))
    | .op pc header args => atom? pc header args
    | .branch sel yes no => do return branchAction sel yes no (← compileCode yes) (← compileCode no)
    | .loop count len body => do return repeatAction count len body (← compileCode body)
end

private theorem finish_related {ctx : Context} {budget : UInt32}
    {x : Option Resident} {y : Option Machine} (h : Option.Rel (R ctx budget) x y) :
    x.bind finish = y.bind VM.finish := by
  cases h with
  | none => rfl
  | some ok => exact ok.2 ▸ finish_view ok.1

/-- Outer none reports a handler outside the proved resident fragment.
Inner none is an actual rejection. The caller supplies the initial resident
workspace and the public cleanup observation follows every successful run. -/
def checkWire (ctx : Context) (wire : Bytes) (s : Resident) : Option (Option Result) :=
  match scan wire with
  | .malformed => some none
  | .success => some (some .marker)
  | .program code => do
    let action ← compileCode code
    return (action.run ctx (.start wire code) s).bind finish

theorem checkWire_eq {ctx : Context} (wire stream : Bytes) (budget : UInt32)
    (lengthAt order : Nat → Nat) (payload : Nat → Bytes) (digests : Fin 7 → Bytes)
    {result : Option Result}
    (checked : checkWire ctx wire (initial stream budget lengthAt order payload digests) = some result) :
    result = evalLeaf ctx wire stream budget.toNat := by
  unfold checkWire at checked
  unfold evalLeaf
  cases scanned : scan wire with
  | malformed | success => simp_all
  | program code =>
    simp only [scanned] at checked
    cases compiled : compileCode code with
    | none => simp [compiled] at checked
    | some action =>
      simp [compiled] at checked
      subst result
      have ran := action.correct (.start wire code) (initial_valid stream budget lengthAt order payload digests ctx)
      simp only [seq, initial_view] at ran
      exact finish_related ran

/-- A recognized wire receives a definitive VM result for every initial
witness and budget. Initial unused workspace bytes and cache slots are arbitrary. -/
theorem checkWire_program {ctx : Context} (wire stream : Bytes) (budget : UInt32)
    (lengthAt order : Nat → Nat) (payload : Nat → Bytes) (digests : Fin 7 → Bytes)
    {code : List Instr} (parsed : scan wire = .program code) (eligible : (compileCode code).isSome) :
    checkWire ctx wire (initial stream budget lengthAt order payload digests) =
      some (evalLeaf ctx wire stream budget.toNat) := by
  cases compiled : compileCode code with
  | none => simp [compiled] at eligible
  | some action =>
    have checked : checkWire ctx wire (initial stream budget lengthAt order payload digests) =
        some ((action.run ctx (.start wire code) (initial stream budget lengthAt order payload digests)).bind finish) := by
      simp [checkWire, parsed, compiled]
    rw [checked, checkWire_eq wire stream budget lengthAt order payload digests checked]

end RegScript.Native.Resident
