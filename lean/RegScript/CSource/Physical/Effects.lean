import RegScript.CSource.Physical.Read
import RegScript.CSource.Physical.Publish
import RegScript.BankSimulation
import RegScript.BankBorrowWrite
import RegScript.NativeBudget
import RegScript.EffectSimulation
import RegScript.CSourceReleaseEffects

namespace RegScript.CSource.Physical
open VM ReleaseWords EffectSimulation DeclaredBanks

/-- Native telemetry is updated with uint32 addition, as in RsResult.
The mathematical count is a single ghost integer for the VM observation. -/
structure Counter where
  native : UInt32
  count : Nat
  exact_count : native = count.toUInt32

def Counter.zero : Counter := ⟨0,0,rfl⟩

def Counter.add (c : Counter) (n : Nat) : Counter :=
  ⟨c.native+n.toUInt32,c.count+n,by simp [c.exact_count, Nat.toUInt32,UInt32.ofNat_add]⟩

/-- The initial budget and the particular reservation are fixed
across all instructions, including routine and batch calls. -/
structure Invocation where
  ticks : Nat
  backing : BatchCursor.Storage
  bankBytes : Nat

structure Machine (ctx : Invocation) where
  table : Table
  valid : table.valid
  fits : table.fits ctx.bankBytes
  bound : ctx.bankBytes ≤ 520000
  balance : Charge.Funded ctx.ticks
  cells : ResidentRegisters.File
  stream : Bytes
  code : Bytes
  dispatched : Counter
  hashCalls : Counter
  hashBlocks : Counter
  cache : Sighash.Cache
  curve : Domain

variable {ctx : Invocation}

def view (m : Machine ctx) : ReleaseMachine.State where
  banks := m.table.view
  remaining := m.balance.work.remaining.toNat
  registers := m.cells.view
  stream := m.stream
  code := m.code
  dispatched := m.dispatched.count
  hashCalls := m.hashCalls.count
  hashBlocks := m.hashBlocks.count
  cache := m.cache
  curve := m.curve

def startIn (ctx : Invocation) (payload : Nat → UInt8) (t : Table)
    (ok : t.valid ∧ t.fits ctx.bankBytes ∧ ctx.bankBytes ≤ 520000)
    (balance : Charge.Funded ctx.ticks) (stream : Bytes) : Machine ctx where
  table := t
  valid := ok.1
  fits := ok.2.1
  bound := ok.2.2
  balance
  cells := ResidentRegisters.empty payload
  stream
  code := []
  dispatched := .zero
  hashCalls := .zero
  hashBlocks := .zero
  cache := ({} : ReleaseMachine.State).cache
  curve := .named 1

theorem startIn_view (ctx : Invocation) (payload : Nat → UInt8) (t : Table)
    (ok : t.valid ∧ t.fits ctx.bankBytes ∧ ctx.bankBytes ≤ 520000)
    (b : Charge.Funded ctx.ticks) (stream : Bytes) :
    view (startIn ctx payload t ok b stream) =
      {banks := t.view, remaining := b.work.remaining.toNat, stream} := rfl

/-- A certified instruction contains the executable physical step and
its equation against a concrete logical instruction. -/
structure Action (ctx : Invocation) (spec : ReleaseMachine.Op α) where
  run : Step (Machine ctx) α
  correct : Refines view run spec

def pureAction (x : α) : Action ctx (pure x) := ⟨pure x,ret view x⟩
def failAction : Action ctx (failure : ReleaseMachine.Op α) := ⟨failure,fail view⟩
def guardAction (p : Prop) [Decidable p] : Action ctx (guard p : ReleaseMachine.Op Unit) :=
  ⟨guard p, require view p⟩
def liftAction (o : Option α) : Action ctx (liftM o) := ⟨liftM o,lifted view o⟩
def bindAction {f : ReleaseMachine.Op α} {g : α → ReleaseMachine.Op β} (a : Action ctx f)
    (b : ∀ x, Action ctx (g x)) : Action ctx (f >>= g) :=
  ⟨a.run >>= (fun x => (b x).run),bindStep view a.correct fun x => (b x).correct⟩

def debit (n : Nat) : Action ctx (ReleaseMachine.debit n) where
  run m := (m.balance.pay n).map (fun b => ((),{m with balance := b}))
  correct := by
    intro m
    have receipt := m.balance.observed n
    by_cases ok : n ≤ m.balance.work.remaining.toNat
    · cases p : m.balance.pay n with
      | none => simp [p,ok] at receipt
      | some b =>
        simp [p,ok] at receipt
        simp [p,view,ReleaseMachine.debit,ok,receipt]
    · have missing : m.balance.pay n = none := by
        cases p : m.balance.pay n with
        | none => rfl
        | some b => simp [p,ok] at receipt
      simp [missing,view,ReleaseMachine.debit,ok]

def codeByte : Action ctx ReleaseMachine.codeByte where
  run m := (ReleaseReaders.byte m.code).map fun (v,tail) => (v,{m with code := tail})
  correct := by
    intro m
    cases h : m.code <;> simp [ReleaseReaders.byte_eq, ReleaseMachine.codeByte, view, h]

def takeCode (n : Nat) : Action ctx (ReleaseMachine.takeCode n) where
  run m := (ReleaseReaders.payload n m.code).map fun (v,tail) => (v,{m with code := tail})
  correct := by
    intro m
    simp only [ReleaseReaders.payload_eq,view,ReleaseMachine.takeCode]
    cases Wire.span n m.code <;> rfl

def takeStream (n : Nat) : Action ctx (ReleaseMachine.takeStream n) where
  run m := (ReleaseReaders.payload n m.stream).map fun (v,tail) => (v,{m with stream := tail})
  correct := by
    intro m
    simp only [ReleaseReaders.payload_eq,view,ReleaseMachine.takeStream]
    cases Wire.span n m.stream <;> rfl

def compactCode : Action ctx ReleaseMachine.compactCode where
  run m := (ReleaseReaders.compact m.code).map fun (v,tail) => (v.toUInt64,{m with code := tail})
  correct := by
    intro m
    simp only [ReleaseReaders.compact_eq,view,ReleaseMachine.compactCode]
    cases readCompact m.code <;> rfl

def compactStream : Action ctx ReleaseMachine.compactStream where
  run m := (ReleaseReaders.compact m.stream).map fun (v,tail) => (v.toUInt64,{m with stream := tail})
  correct := by
    intro m
    simp only [ReleaseReaders.compact_eq,view,ReleaseMachine.compactStream]
    cases readCompact m.stream <;> rfl

private def update (m : Machine ctx) (out : Option (α × Table))
    (good : ∀ u t, out = some (u,t) → t.valid ∧ t.fits ctx.bankBytes) : Option (α × Machine ctx) :=
  match out with
  | some (u,t) => some (u,{m with table := t,valid := (good u t rfl).1,fits := (good u t rfl).2})
  | none => none

private theorem update_view (m : Machine ctx) (out : Option (α × Table))
    (good : ∀ u t, out = some (u,t) → t.valid ∧ t.fits ctx.bankBytes) :
    (update m out good).map (fun (u,z) => (u,view z)) =
      DeclaredBanks.observe (view m) (install ⟨m.table,m.balance.work.remaining.toNat⟩ out) := by
  cases out with
  | none => rfl
  | some pair => cases pair; rfl

def Machine.pushInput (m : Machine ctx) (id : Nat) (ow : Bool)
    (x : ResidentRegisters.BankInput) {v : Bytes} (names : x.names m.cells v) :
    Option (Unit × Machine ctx) :=
  update m (m.cells.push ctx.backing ctx.bankBytes m.table id ow x) fun _ _ h => by
    rw [m.cells.push_eq ctx.backing m.valid m.fits m.bound id ow names] at h
    exact ⟨table_push_valid _ _ _ _ m.valid h,update_fits m.fits h⟩

theorem Machine.pushInput_eq (m : Machine ctx) (id : Nat) (ow : Bool)
    (x : ResidentRegisters.BankInput) {v : Bytes} (names : x.names m.cells v) :
    (m.pushInput id ow x names).map (fun (u,z) => (u,view z)) =
      ReleaseMachine.push id ow v (view m) := by
  rw [Machine.pushInput,update_view,m.cells.push_eq ctx.backing m.valid m.fits m.bound id ow names]
  exact push_sim ⟨m.table,m.balance.work.remaining.toNat⟩ (view m) id ow v m.valid

def push (id : Nat) (ow : Bool) (v : Bytes) : Action ctx (ReleaseMachine.push id ow v) where
  run m := m.pushInput id ow (.buffer v) (v := v) rfl
  correct m := m.pushInput_eq id ow (.buffer v) (v := v) rfl

def Machine.replaceInput (m : Machine ctx) (id age : Nat)
    (x : ResidentRegisters.BankInput) {v : Bytes} (names : x.names m.cells v) :
    Option (Unit × Machine ctx) :=
  update m (m.cells.replace ctx.backing ctx.bankBytes m.table id age x) fun _ _ h => by
    rw [m.cells.replace_eq ctx.backing m.valid m.fits m.bound id age names] at h
    exact ⟨table_replace_valid _ _ _ _ m.valid h,update_fits m.fits h⟩

theorem Machine.replaceInput_eq (m : Machine ctx) (id age : Nat)
    (x : ResidentRegisters.BankInput) {v : Bytes} (names : x.names m.cells v) :
    (m.replaceInput id age x names).map (fun (u,z) => (u,view z)) =
      ReleaseMachine.replace id age v (view m) := by
  rw [Machine.replaceInput,update_view,m.cells.replace_eq ctx.backing m.valid m.fits m.bound id age names]
  exact replace_sim ⟨m.table,m.balance.work.remaining.toNat⟩ (view m) id age v m.valid

def pop (id : Nat) (front : Bool) : Action ctx (ReleaseMachine.pop id front) where
  run m := update m (m.cells.pop ctx.backing ctx.bankBytes m.table id front) fun _ _ h => by
    rw [m.cells.pop_eq ctx.backing m.valid m.fits m.bound] at h
    exact ⟨table_pop_valid _ _ _ m.valid h,update_fits m.fits h⟩
  correct := by
    intro m
    rw [update_view,m.cells.pop_eq ctx.backing m.valid m.fits m.bound]
    exact pop_sim ⟨m.table,m.balance.work.remaining.toNat⟩ (view m) id front m.valid

def peek (id age : Nat) : Action ctx (ReleaseMachine.peek id age) where
  run m := (m.cells.peek ctx.backing ctx.bankBytes m.table id age).map (·,m)
  correct := by
    intro m
    dsimp only
    rw [m.cells.peek_eq ctx.backing m.valid m.fits m.bound]
    let q : Storage := ⟨m.table,m.balance.work.remaining.toNat⟩
    have h := peek_sim q (view m) id age m.valid
    change _ = ReleaseMachine.peek id age (q.view (view m))
    rw [←h]
    cases found : m.table.peek id age <;> simp [Storage.peek,q,observe,found,Storage.view,view]

def readBank (id age : Nat) : Action ctx (ReleaseMachine.readBank id age) :=
  bindAction (peek id age) fun v => bindAction (debit (units v.length)) fun _ => pureAction v

def count (id : Nat) : Action ctx (do let b ← ReleaseMachine.bank id; pure b.values.length) where
  run m := m.table.banks[id]?.map (fun d => (d.count,m))
  correct := by
    intro m
    cases found : m.table.banks[id]? <;>
      simp [ReleaseMachine.bank,Table.view,view,Descriptor.view,Descriptor.ring,Descriptor.resident,
        Resident.view,found,StateT.bind,bind,pure] <;> rfl

def source (ord : Option Nat) (sel : UInt8) : Action ctx (ReleaseMachine.source ord sel) := by
  rw [←MemoryServices.source_eq]
  unfold MemoryServices.source
  cases tag : MemoryServices.decode sel ord.isSome with
  | reg r =>
    refine ⟨fun m => (m.cells.read r).map (fun v => (v,m)),fun m => ?_⟩
    change ((m.cells.read r).map (fun v => (v,m))).map _ = _
    rw [ResidentRegisters.File.read_eq]
    rfl
  | bytes bs => exact pureAction bs
  | ordinal => exact bindAction (liftAction ord) (fun v => pureAction [v.toUInt8])
  | invalid => exact failAction
  | bank id mode =>
    dsimp only [RestrictedC.BankSelector.lookup]
    split
    · exact readBank id mode
    · apply bindAction (liftAction ord)
      intro i
      -- Only the count is read; the physical step needs no list of live values.
      refine ⟨do let n ← (count id).run
                 guard (i < n)
                 (readBank id (if mode = MemoryServices.bankSelector.newest then i else n-1-i)).run, ?_⟩
      have related := bindStep (view (ctx := ctx)) (count id).correct fun n =>
        bindStep view (require view (i < n)) fun _ =>
          (readBank id (if mode = MemoryServices.bankSelector.newest then i else n-1-i)).correct
      simpa only [ReleaseMachine.bankCount,bind_assoc,pure_bind,MemoryServices.read_eq] using related

def write (dst : Nat) (v : Bytes) : Action ctx (ReleaseMachine.write dst v) := by
  by_cases stack : dst = 15
  · subst dst; exact push 0 false v
  · by_cases sizes : dst < 15 ∧ v.length ≤ 520
    · let r : Register := ⟨dst,sizes.1⟩
      exact ⟨fun m => some ((),{m with cells := m.cells.write r v sizes.2}), fun m =>
        (m.cells.write_eq r v sizes.2 (view m) rfl).symm⟩
    · refine ⟨failure,?_⟩
      intro m
      simp [ReleaseMachine.write,stack,sizes,guard,failure,StateT.bind,bind]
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
