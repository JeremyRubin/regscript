import RegScript.CSource.Physical.Effects
import RegScript.CSource.Physical.Value

namespace RegScript.CSource.Physical
open VM ReleaseWords EffectSimulation DeclaredBanks ResidentRegisters

variable {ctx : Invocation}

def Machine.value (m : Machine ctx) (x : ValueInput) : Bytes :=
  x.bytes (m.cells.shared ctx.backing ctx.bankBytes m.table.arena)

def Machine.live (m : Machine ctx) (x : ValueInput) : Prop :=
  x.names m.cells ctx.backing m.table (m.value x)

private def observeSource (out : ValueInput × Machine ctx) :=
  (out.2.value out.1,view out.2)

/-- rs_source can return a pointer into the live workspace. A caller
may consume the bytes or forward that pointer to the next write. -/
structure Source (ctx : Invocation) (spec : ReleaseMachine.Op Bytes) where
  run : Step (Machine ctx) ValueInput
  live : ∀ m x t, run m = some (x,t) → t.live x
  correct : ∀ m, (run m).map observeSource = spec (view m)

private def beforeSource {f : ReleaseMachine.Op α} {g : α → ReleaseMachine.Op Bytes}
    (a : Action ctx f) (next : ∀ u, Source ctx (g u)) : Source ctx (f >>= g) where
  run := a.run >>= fun u => (next u).run
  live m x t hit := by
    obtain ⟨⟨u,s⟩,_,ok⟩ := Option.bind_eq_some_iff.mp hit
    exact (next u).live s x t ok
  correct m := by
    change ((a.run m).bind fun z => (next z.1).run z.2).map _ =
      (f (view m)).bind fun z => g z.1 z.2
    rw [← a.correct m]
    cases a.run m with
    | none => rfl
    | some pair => exact (next pair.1).correct pair.2

private def constant (v : Bytes) : Source ctx (pure v) where
  run m := some (.buffer v,m)
  live _ _ _ hit := by cases hit; rfl
  correct _ := rfl

private def register (r : Register) :
    Source ctx (do return (← get).registers r) where
  run m := (m.cells.input r).map (·,m)
  live m x t hit := by
    obtain ⟨_,got,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    exact m.cells.input_names ctx.backing ctx.bankBytes m.table r got
  correct m := by
    simp only [Option.map_map,Function.comp_def,observeSource,Machine.value]
    have named := m.cells.input_bytes ctx.backing ctx.bankBytes m.table r
    rw [File.input_eq,Option.map_some] at named
    rw [File.input_eq,Option.map_some,Option.some.inj named]
    rfl

private def bankInput (id age : Nat) : Source ctx (ReleaseMachine.readBank id age) where
  run m := do
    let x ← m.cells.bankInput ctx.backing ctx.bankBytes m.table id age
    let balance ← m.balance.pay (units x.length)
    return (x,{m with balance})
  live m x t hit := by
    simp only [bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,got,_,_,eq⟩ := hit
    cases eq
    exact m.cells.bankInput_names ctx.backing m.valid m.fits m.bound got
  correct m := by
    have values := m.cells.bankInput_bytes ctx.backing m.valid m.fits m.bound id age
    rw [← (readBank id age).correct m]
    simp only [readBank,bindAction,peek,pureAction,debit,StateT.bind,bind,
      m.cells.peek_eq ctx.backing m.valid m.fits m.bound,← values]
    cases hit : m.cells.bankInput ctx.backing ctx.bankBytes m.table id age with
    | none => rfl
    | some x =>
      simp only [Option.map_some,Option.bind_some,ValueInput.bytes_length]
      cases m.balance.pay (units x.length) <;> rfl

def select (ord : Option Nat) (sel : UInt8) : Source ctx (ReleaseMachine.source ord sel) := by
  rw [← MemoryServices.source_eq]
  unfold MemoryServices.source
  cases MemoryServices.decode sel ord.isSome with
  | reg r => exact register r
  | bytes v => exact constant v
  | ordinal => exact beforeSource (liftAction ord) fun i => constant [i.toUInt8]
  | invalid => exact ⟨failure,(by intro _ _ _ h; cases h),fun _ => rfl⟩
  | bank id mode =>
    simp only [RestrictedC.BankSelector.lookup,MemoryServices.read_eq]
    split
    · exact bankInput id mode
    · apply beforeSource (liftAction ord)
      intro i
      unfold ReleaseMachine.bankCount
      apply beforeSource (count id)
      intro n
      exact beforeSource (guardAction _) fun _ => bankInput id _

def source (ord : Option Nat) (sel : UInt8) : Action ctx (ReleaseMachine.source ord sel) where
  run m := ((select ord sel).run m).map (fun (x,t) => (t.value x,t))
  correct m := by
    rw [← (select ord sel).correct m]
    simp only [Option.map_map]
    rfl

def words (ord : Option Nat) : ReleaseWords.Effects (Machine ctx) where
  codeByte := codeByte.run
  takeStream n := (takeStream n).run
  compactStream := compactStream.run
  source sel := (source ord sel).run
  debit n := (debit n).run
  write d v := (write d v).run

theorem words_sim (ord : Option Nat) :
    EffectSimulation.Words (view (ctx := ctx)) (words ord) (ReleaseMachine.effects ord) :=
  ⟨codeByte.correct,fun n => (takeStream n).correct,compactStream.correct,
    fun sel => (source ord sel).correct,fun n => (debit n).correct,fun d v => (write d v).correct⟩

end RegScript.CSource.Physical
