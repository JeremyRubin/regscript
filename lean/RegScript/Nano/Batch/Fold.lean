import RegScript.Nano.Batch.Records
import RegScript.Nano.Batch.Stage

namespace RegScript.NanoBase.WalkBatch
open ReleaseBatch ControlBranch

/-- An open routine record installs its arguments in consecutively
numbered registers. The final argument invokes it immediately. -/
inductive Phase where
  | ready
  | args (routine dest : Nat)
deriving DecidableEq

def phase (id dst left : Nat) : Phase := if left=0 then .ready else .args id dst

def continueVisit (e : Effects σ) (banks : Bytes) (ord : Nat) (ph : Phase)
    (args : List Arg) (calls : List Call) (ages : List Nat) (s : σ) : Option σ :=
  match ph with
  | .ready => visit e banks ord calls ages s
  | .args id dst =>
    (loadArgs e banks args dst ages s).bind (fun a => (e.call id ord a.2).bind (fun t => visit e banks ord calls a.1 t))

def finishStep (e : Effects σ) (ord id k : Nat) (a : List Nat × σ) : Option (List Nat × σ) :=
  if k=0 then (e.call id ord a.2).map (fun s => (a.1,s)) else some a

def openStep (e : Effects σ) (ord id k : Nat) (ages : List Nat) (s : σ) : Option (List Nat × σ) := do
  let t ← e.debit 1 s
  finishStep e ord id k (ages,e.dispatch t)

def loadStep (e : Effects σ) (banks : Bytes) (ord id dst k : Nat) (arg : Arg)
    (ages : List Nat) (s : σ) : Option (List Nat × σ) := do
  let a ← load e banks dst ages s arg
  finishStep e ord id k a

private theorem finishing (e : Effects σ) (banks : Bytes) (ord id dst : Nat)
    (args : List Arg) (calls : List Call) (x : List Nat × σ) :
    ((finishStep e ord id args.length x).bind (fun a => continueVisit e banks ord (phase id dst args.length) args calls a.1 a.2))=
      continueVisit e banks ord (.args id dst) args calls x.1 x.2 := by
  cases args with
  | nil =>
    simp only [finishStep,phase,List.length_nil,if_true,continueVisit,loadArgs,Option.bind_some]
    cases e.call id ord x.2 <;> rfl
  | cons a args => rfl

private theorem opening (e : Effects σ) (banks : Bytes) (ord id : Nat) (args : List Arg)
    (calls : List Call) (ages : List Nat) (s : σ) :
    ((openStep e ord id args.length ages s).bind fun a => continueVisit e banks ord (phase id 0 args.length) args calls a.1 a.2)=
      visit e banks ord (⟨id,args⟩::calls) ages s := by
  unfold openStep
  rw [visit,invoke]
  cases paid : e.debit 1 s with
  | none => rfl
  | some t =>
    simp only [bind,Option.bind_some,finishing]
    simp only [continueVisit]
    cases loadArgs e banks args 0 ages (e.dispatch t) with
    | none => rfl
    | some next => simp only [Option.bind_some];cases e.call id ord next.2 <;> rfl

private theorem loading (e : Effects σ) (banks : Bytes) (ord id dst : Nat) (a : Arg)
    (args : List Arg) (calls : List Call) (ages : List Nat) (s : σ) :
    ((loadStep e banks ord id dst args.length a ages s).bind fun x =>
      continueVisit e banks ord (phase id (dst+1) args.length) args calls x.1 x.2)=
      continueVisit e banks ord (.args id dst) (a::args) calls ages s := by
  unfold loadStep
  conv => rhs;rw [continueVisit,loadArgs]
  cases got : load e banks dst ages s a with
  | none => rfl
  | some x =>
    simp only [bind,Option.bind_some]
    cases args with
    | nil => simp only [finishStep,phase,List.length_nil,if_true,continueVisit,loadArgs,Option.bind_some];cases e.call id ord x.2 <;> rfl
    | cons _ _ => rfl

def stages (step : Nat → Plan m) (off size : Nat) : Plan m :=
  ((List.range' off size).map step).foldr Plan.seq TapeWalk.skip

theorem stages_succ (step : Nat → Plan m) (off k : Nat) : stages step off (k+1)=(step off).seq (stages step (off+1) k) := by
  simp [stages,List.range'_succ]

theorem gaps (step : Nat → Plan m) (off n rest : Nat) (f : Frame m)
    (cold : ∀ j,off≤j → j<off+n → eval (step j) f=some f) :
    eval (stages step off (n+rest)) f=eval (stages step (off+n) rest) f := by
  induction n generalizing off with
  | zero => simp
  | succ n ih =>
    rw [show n+1+rest=(n+rest)+1 by omega,stages_succ,eval,cold off (by omega) (by omega),Option.bind_some,
      ih (off+1) (fun j low high => cold j (by omega) (by omega)),show off+1+n=off+(n+1) by omega]

abbrev VisitState (m : Nat) (σ : Type) := Phase → Nat → Nat → Frame m → List Nat → σ → Prop

/-- The record and argument lemmas supply the two physical effects.
These premises cover a single hot token and its local frame change. -/
structure VisitSteps (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (arities banks payload : Bytes) (e : Effects σ) (ord arityStart bankStart finish : Nat)
    (holds : VisitState m σ) : Prop where
  cursor : ∀ ph k off f ages st,holds ph k off f ages st → TapeInvocation.readWord f (byteCursor p.scratch).pin=off
  header : ∀ off f ages st,holds .ready 0 off f ages st → ∀ wire id rest arity,
    wire <:+ payload → off+wire.length=finish → u32 wire=some (id,rest) → arities[id]?=some arity →
    Option.Rel (fun g a => holds (phase id 0 arity.toNat) arity.toNat (finish-rest.length) g a.1 a.2)
      (eval (stage p fee call arityStart arities.length bankStart banks.length off finish) f) (openStep e ord id arity.toNat ages st)
  arg : ∀ id dst k off f ages st,holds (.args id dst) (k+1) off f ages st → ∀ wire a rest,
    wire <:+ payload → off+wire.length=finish → readArg banks.length wire=some (a,rest) →
    Option.Rel (fun g x => holds (phase id (dst+1) k) k (finish-rest.length) g x.1 x.2)
      (eval (stage p fee call arityStart arities.length bankStart banks.length off finish) f) (loadStep e banks ord id dst k a ages st)

private theorem VisitSteps.cold (one : VisitSteps p fee call arities banks payload e ord arityStart bankStart finish holds)
    (ph k off f ages st) (held : holds ph k off f ages st) (j : Nat) (before : j<off) (room : j<2^32) :
    eval (stage p fee call arityStart arities.length bankStart banks.length j finish) f=some f := by
  rw [stage_eq _ _ _ _ _ _ _ _ _ _ room,one.cursor _ _ _ _ _ _ held,if_neg (by omega)]

private abbrev runs (ph : Phase) (k : Nat) := ph=.ready ↔ k=0

/-- The scalar loop traverses the complete admitted byte payload.
Only the first byte of a token mutates the state. All other offsets skip.
Record dispatch, argument writes and final-argument calls run in order. -/
theorem foldVisit (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (arities banks payload : Bytes) (e : Effects σ) (ord arityStart bankStart finish : Nat) (bound : finish<2^32)
    (holds : VisitState m σ) (one : VisitSteps p fee call arities banks payload e ord arityStart bankStart finish holds)
    (wire : Bytes) (k : Nat) (args : List Arg) (calls : List Call) (rec : Records arities banks.length wire k args calls)
    (off : Nat) (ph : Phase) (f : Frame m) (ages : List Nat) (st : σ) (suffix : wire <:+ payload)
    (endPos : off+wire.length=finish) (legal : runs ph k) (start : holds ph k off f ages st) :
    let step := fun j => stage p fee call arityStart arities.length bankStart banks.length j finish
    Option.Rel (fun out t => ∃ as,holds .ready 0 finish out as t)
      (eval (stages step off wire.length) f) (continueVisit e banks ord ph args calls ages st) := by
  let step := fun j => stage p fee call arityStart arities.length bankStart banks.length j finish
  dsimp only
  induction rec generalizing off ph f ages st with
  | done_ =>
    have h := legal.mpr rfl
    subst ph
    have last : off=finish := by simpa using endPos
    exact .some ⟨ages,last ▸ start⟩
  | @record id rest arity args calls wire read width onward ih =>
    have eq := legal.mpr rfl
    subst ph
    have next := one.header off f ages st start wire id rest arity suffix endPos read width
    have short := (UlebWidth.width_eq read).2.1
    have less := (u32_suffix read).length_le
    have ext := (u32_suffix read).trans suffix
    let skip := wire.length-rest.length-1
    have span : wire.length=(skip+rest.length)+1 := by dsimp [skip];omega
    rw [span,stages_succ,eval]
    change Option.Rel _ ((eval (step off) f).bind _) (visit e banks ord (⟨id,args⟩::calls) ages st)
    rw [←opening, onward.count]
    apply LoopOrdinal.bind next
    intro g pair waiting
    have cursor : off+1+skip=finish-rest.length := by dsimp [skip];omega
    rw [gaps step (off+1) skip rest.length g (fun j _ hi => one.cold _ _ _ _ _ _ waiting j (by omega) (by omega)),cursor]
    apply ih _ _ _ _ _ ext (by omega) _ waiting
    simp [runs,phase]
  | @argument a rest k args calls wire read shorter small onward ih =>
    cases ph with
    | ready => exact False.elim (by have := legal.mp rfl;omega)
    | args id dst =>
      have next := one.arg id dst k off f ages st start wire a rest suffix endPos read
      let skip := wire.length-rest.length-1
      have span : wire.length=(skip+rest.length)+1 := by dsimp [skip];omega
      rw [span,stages_succ,eval,←loading, onward.count]
      apply LoopOrdinal.bind next
      intro g pair waiting
      have cursor : off+1+skip=finish-rest.length := by dsimp [skip];omega
      rw [gaps step (off+1) skip rest.length g (fun j _ hi => one.cold _ _ _ _ _ _ waiting j (by omega) (by omega)),cursor]
      apply ih _ _ _ _ _ (shorter.trans suffix) (by omega) _ waiting
      simp [runs,phase]

end RegScript.NanoBase.WalkBatch
