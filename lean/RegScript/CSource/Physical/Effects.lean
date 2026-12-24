import RegScript.CSource.Batch.Age
import RegScript.CSource.Physical.Curve
import RegScript.CSource.Physical.Receive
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
  bound : ctx.bankBytes ≤ 522000
  balance : Charge.Funded ctx.ticks
  cells : ResidentRegisters.File
  order : BatchCursor.Order
  cursorMemory : BankMemmove.Memory
  stream : Bytes
  code : Bytes
  dispatched : Counter
  hashCalls : Counter
  hashBlocks : Counter
  cache : Sighash.Cache
  curve : StoredCurve

variable {ctx : Invocation}

def view (m : Machine ctx) : ReleaseMachine.State where
  banks := m.table.view
  ages := BatchCursor.image m.order m.cursorMemory BatchCursor.ageOrigin ctx.backing.slots
  remaining := m.balance.work.remaining.toNat
  registers := m.cells.view
  stream := m.stream
  code := m.code
  dispatched := m.dispatched.count
  hashCalls := m.hashCalls.count
  hashBlocks := m.hashBlocks.count
  cache := m.cache
  curve := CurveLoad.installed m.curve.arg

def startIn (order : BatchCursor.Order) (ctx : Invocation) (payload : Nat → UInt8) (t : Table)
    (ok : t.valid ∧ t.fits ctx.bankBytes ∧ ctx.bankBytes ≤ 522000)
    (balance : Charge.Funded ctx.ticks) (stream : Bytes) : Machine ctx where
  table := t
  valid := ok.1
  fits := ok.2.1
  bound := ok.2.2
  balance
  cells := ResidentRegisters.empty payload
  order
  cursorMemory := BatchCursor.reset ctx.backing.mem BatchCursor.ageOrigin ctx.backing.slots
  stream
  code := []
  dispatched := .zero
  hashCalls := .zero
  hashBlocks := .zero
  cache := ({} : ReleaseMachine.State).cache
  curve := .initial

theorem startIn_view (order : BatchCursor.Order) (ctx : Invocation) (payload : Nat → UInt8) (t : Table)
    (ok : t.valid ∧ t.fits ctx.bankBytes ∧ ctx.bankBytes ≤ 522000)
    (b : Charge.Funded ctx.ticks) (stream : Bytes) :
    view (startIn order ctx payload t ok b stream) =
      {banks := t.view, ages := List.replicate ctx.backing.slots 0,
       remaining := b.work.remaining.toNat, stream} := by
  simp only [view,startIn,BatchCursor.reset_image]
  rfl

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

open BatchCursor (ageOrigin)

/-- For an odd selector the signed native sum has the same natural-word
interpretation as the reader's delta. An even selector replaces the age. -/
def cursorNext (previous : UInt32) (selector n : Nat) : Int :=
  if selector % 2 = 1 then ReleaseBatch.nextAge previous.toNat n else n

theorem cursorNext_word (previous n : UInt32) (selector : Nat) :
    cursorNext previous selector n.toNat =
      if selector % 2 = 1 then (BatchAge.age previous n).toInt else (n.toNat : Int) := by
  rw [cursorNext,BatchAge.age_eq]

private def stepCursor (selector n : Nat) (m : Machine ctx) : Option (Nat × Machine ctx) :=
  let slot := (selector-1)/2
  if slot < ctx.backing.slots then
    let next := cursorNext (BatchCursor.get m.order m.cursorMemory ageOrigin slot) selector n
    if 0 ≤ next ∧ next < 2^32 then
      let cursorMemory := BatchCursor.put m.order m.cursorMemory ageOrigin slot next.toNat.toUInt32
      some (next.toNat,{m with cursorMemory})
    else none
  else none

private theorem cursorSpec (selector n : Nat) (s : ReleaseMachine.State) :
    ReleaseMachine.moveCursor selector n s =
      s.ages[(selector-1)/2]?.bind fun old =>
        let next := if selector % 2 = 1 then ReleaseBatch.nextAge old n else (n : Int)
        if 0 ≤ next ∧ next < 2^32 then some (next.toNat,
          {s with ages := s.ages.set ((selector-1)/2) next.toNat}) else none := by
  have bindRun {α β : Type} (op : ReleaseMachine.Op α) (k : α → ReleaseMachine.Op β)
      (state : ReleaseMachine.State) :
      (op >>= k) state = (op state).bind (fun p => k p.1 p.2) := rfl
  have state : (get : ReleaseMachine.Op ReleaseMachine.State) s = some (s,s) := rfl
  simp only [ReleaseMachine.moveCursor,bindRun,state,Option.bind_some]
  cases s.ages[(selector-1)/2]? with
  | none => rfl
  | some old =>
    have lifted : (liftM (some old) : ReleaseMachine.Op Nat) s = some (old,s) := rfl
    simp only [lifted,Option.bind_some,guard]
    split <;> split <;> rfl

def moveCursor (selector n : Nat) : Action ctx (ReleaseMachine.moveCursor selector n) where
  run := stepCursor selector n
  correct := by
    intro m
    rw [cursorSpec]
    let slot := (selector-1)/2
    by_cases live : slot < ctx.backing.slots
    · have atSlot : (view m).ages[(selector-1)/2]? =
          some (BatchCursor.get m.order m.cursorMemory ageOrigin slot).toNat :=
        BatchCursor.image_slot _ _ _ _ _ live
      rw [atSlot,Option.bind_some]
      unfold stepCursor
      rw [if_pos live]
      dsimp only
      simp only [← cursorNext.eq_def,slot]
      split
      · rename_i fits
        have word {next : Int} (h : 0 ≤ next ∧ next < 2^32) :
            next.toNat.toUInt32.toNat = next.toNat := Nat.mod_eq_of_lt (by omega)
        simp only [Option.map_some,view,BatchCursor.put_image,word fits]
      · rfl
    · have miss : (view m).ages[(selector-1)/2]? = none :=
        List.getElem?_eq_none (by simpa [view,BatchCursor.image,slot] using Nat.le_of_not_gt live)
      rw [miss,stepCursor,if_neg live]
      rfl

/-- A successful move stores the selected native word, before any
subsequent lookup in the bank. All other machine fields are preserved. -/
theorem moveCursor_step {selector n age : Nat} {m t : Machine ctx}
    (moved : (moveCursor selector n).run m = some (age,t)) :
    let slot := (selector-1)/2
    slot < ctx.backing.slots ∧ age < 2^32 ∧
    cursorNext (BatchCursor.get m.order m.cursorMemory ageOrigin slot) selector n = age ∧
    t = {m with cursorMemory := BatchCursor.put m.order m.cursorMemory ageOrigin slot age.toUInt32} := by
  simp only [moveCursor,stepCursor] at moved
  split at moved
  · rename_i live
    split at moved
    · rename_i fits
      cases moved
      exact ⟨live,by omega,by omega,rfl⟩
    · contradiction
  · contradiction

theorem moveCursor_outside {selector n age : Nat} {m t : Machine ctx}
    (moved : (moveCursor selector n).run m = some (age,t))
    (q : CellWrite.Pointer) (outside : ¬ BatchCursor.inCursors ageOrigin ctx.backing.slots q) :
    t.cursorMemory q = m.cursorMemory q ∧ t.table = m.table ∧ t.cells = m.cells := by
  obtain ⟨live,_,_,rfl⟩ := moveCursor_step moved
  exact ⟨BatchCursor.put_outside _ _ _ _ _ _ live q outside,rfl,rfl⟩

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

def Machine.pushFrontInput (m : Machine ctx) (id : Nat)
    (x : ResidentRegisters.ValueInput) {v : Bytes} (names : x.names m.cells ctx.backing m.table v) :
    Option (Unit × Machine ctx) :=
  update m (m.cells.pushFront ctx.backing ctx.bankBytes m.table id x) fun _ _ h => by
    rw [m.cells.pushFront_eq ctx.backing m.valid m.fits m.bound id names] at h
    exact ⟨table_pushFront_valid _ _ _ m.valid h,update_fits m.fits h⟩

theorem Machine.pushFrontInput_eq (m : Machine ctx) (id : Nat)
    (x : ResidentRegisters.ValueInput) {v : Bytes} (names : x.names m.cells ctx.backing m.table v) :
    (m.pushFrontInput id x names).map (fun (u,z) => (u,view z)) =
      ReleaseMachine.pushFront id v (view m) := by
  rw [Machine.pushFrontInput,update_view,m.cells.pushFront_eq ctx.backing m.valid m.fits m.bound id names]
  exact pushFront_sim ⟨m.table,m.balance.work.remaining.toNat⟩ (view m) id v m.valid

def Machine.pushInput (m : Machine ctx) (id : Nat) (ow : Bool)
    (x : ResidentRegisters.ValueInput) {v : Bytes} (names : x.names m.cells ctx.backing m.table v) :
    Option (Unit × Machine ctx) :=
  update m (m.cells.push ctx.backing ctx.bankBytes m.table id ow x) fun _ _ h => by
    rw [m.cells.push_eq ctx.backing m.valid m.fits m.bound id ow names] at h
    exact ⟨table_push_valid _ _ _ _ m.valid h,update_fits m.fits h⟩

theorem Machine.pushInput_eq (m : Machine ctx) (id : Nat) (ow : Bool)
    (x : ResidentRegisters.ValueInput) {v : Bytes} (names : x.names m.cells ctx.backing m.table v) :
    (m.pushInput id ow x names).map (fun (u,z) => (u,view z)) =
      ReleaseMachine.push id ow v (view m) := by
  rw [Machine.pushInput,update_view,m.cells.push_eq ctx.backing m.valid m.fits m.bound id ow names]
  exact push_sim ⟨m.table,m.balance.work.remaining.toNat⟩ (view m) id ow v m.valid

def push (id : Nat) (ow : Bool) (v : Bytes) : Action ctx (ReleaseMachine.push id ow v) where
  run m := m.pushInput id ow (.buffer v) (v := v) rfl
  correct m := m.pushInput_eq id ow (.buffer v) (v := v) rfl

def Machine.replaceInput (m : Machine ctx) (id age : Nat)
    (x : ResidentRegisters.ValueInput) {v : Bytes} (names : x.names m.cells ctx.backing m.table v) :
    Option (Unit × Machine ctx) :=
  update m (m.cells.replace ctx.backing ctx.bankBytes m.table id age x) fun _ _ h => by
    rw [m.cells.replace_eq ctx.backing m.valid m.fits m.bound id age names] at h
    exact ⟨table_replace_valid _ _ _ _ m.valid h,update_fits m.fits h⟩

theorem Machine.replaceInput_eq (m : Machine ctx) (id age : Nat)
    (x : ResidentRegisters.ValueInput) {v : Bytes} (names : x.names m.cells ctx.backing m.table v) :
    (m.replaceInput id age x names).map (fun (u,z) => (u,view z)) =
      ReleaseMachine.replace id age v (view m) := by
  rw [Machine.replaceInput,update_view,m.cells.replace_eq ctx.backing m.valid m.fits m.bound id age names]
  exact replace_sim ⟨m.table,m.balance.work.remaining.toNat⟩ (view m) id age v m.valid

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

end RegScript.CSource.Physical
