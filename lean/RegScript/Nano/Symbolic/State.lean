import RegScript.Nano.Symbolic.Ticks
import RegScript.Nano.Symbolic.Program
import RegScript.ReleaseBankOps

namespace RegScript.NanoBase.Symbolic
open Std.Tactic.BVDecide ShaMessage

structure Bank where
  shape : BankStorage.Shape
  values : List Value

structure State where
  registers : Register → Value := fun _ => []
  banks : List Bank
  ages : List Nat
  stream : Value
  remaining : Ticks
  dispatched : BVExpr 32 := .const 0
  hashCalls : BVExpr 32 := .const 0
  hashBlocks : BVExpr 32 := .const 0
  curve : VM.Domain := .named 1

def Bank.read (env : BVExpr.Assignment) (b : Bank) : ReleaseMachine.Bank :=
  ⟨b.shape,b.values.map (readValue env)⟩

/-- Only digest cache hits for the current site matter. Statistics are
observed at the width of the public receipt. The remaining balance stays
exact since subsequent debits use it for admission. -/
structure RepresentsCode (env : BVExpr.Assignment) (ctx : VM.Context) (args : Bytes)
    (s : State) (t : ReleaseMachine.State) : Prop where
  registers : ∀ r, readValue env (s.registers r) = t.registers r
  banks : s.banks.map (Bank.read env) = t.banks
  ages : s.ages = t.ages
  stream : readValue env s.stream = t.stream
  remaining : s.remaining.eval env = t.remaining
  curve : s.curve = t.curve
  cache : t.cache.view.Agrees ctx
  code : t.code = args
  dispatched : s.dispatched.eval env = BitVec.ofNat 32 t.dispatched
  hashCalls : s.hashCalls.eval env = BitVec.ofNat 32 t.hashCalls
  hashBlocks : s.hashBlocks.eval env = BitVec.ofNat 32 t.hashBlocks

abbrev Represents (env : BVExpr.Assignment) (ctx : VM.Context) := RepresentsCode env ctx []

def start (d : ReleaseControl.Directory) (length budget : Nat) : State :=
  { banks := (ReleaseInterpreter.initialBanks d.banks).map fun b =>
      ⟨b.shape,b.values.map (List.map literal)⟩
    ages := List.replicate d.cursorBanks.length 0
    stream := symbolic length
    remaining := .known budget }

theorem literal_eq (env : BVExpr.Assignment) (xs : Bytes) :
    readValue env (xs.map literal) = xs := by
  simp [readValue,List.map_map,show byte env ∘ literal = id from rfl]

theorem start_eq (w : Vector UInt8 n) (ctx : VM.Context) (d : ReleaseControl.Directory)
    (ticks : Nat) :
    Represents (assignment w) ctx (start d n ticks) (Program.initial d w.toList ticks) := by
  refine ⟨fun _ => rfl,?_,rfl,bytes_eq w,rfl,rfl,Native.DigestCache.empty_agrees _ _ _,rfl,
    rfl,rfl,rfl⟩
  simp only [start,Program.initial,List.map_map,Function.comp_def,Bank.read,literal_eq]
  simp

variable {env : BVExpr.Assignment} {ctx : VM.Context} {s : State} {t : ReleaseMachine.State}

def exhausted (s : State) : Predicate := .const s.stream.isEmpty

theorem exhausted_eq (h : Represents env ctx s t) :
    (exhausted s).eval env = t.stream.isEmpty := by
  rw [← h.stream]
  change s.stream.isEmpty = _
  simp [readValue]

def debit (k : Nat) (s : State) : Paths State :=
  do return {s with remaining := ← s.remaining.charge k}

theorem debit_eq {args : Bytes} (k : Nat) (h : RepresentsCode env ctx args s t) :
    Option.Rel (RepresentsCode env ctx args) ((debit k s).eval env)
      ((ReleaseMachine.debit k t).map Prod.snd) := by
  have ok := Ticks.charge_eq env k s.remaining
  rw [h.remaining] at ok
  rw [debit, Paths.eval_bind]
  unfold ReleaseMachine.debit
  by_cases enough : k ≤ t.remaining
  · rw [if_pos enough] at ok ⊢
    cases he : (s.remaining.charge k).eval env with
    | none => rw [he] at ok; contradiction
    | some x =>
      rw [he, Option.map_some] at ok
      exact .some {h with remaining := Option.some.inj ok}
  · rw [if_neg enough] at ok ⊢
    cases he : (s.remaining.charge k).eval env with
    | none => exact .none
    | some x => rw [he] at ok; contradiction

def bump (x : BVExpr 32) (n : Nat) : BVExpr 32 :=
  .bin x .add (.const (BitVec.ofNat 32 n))

theorem bump_eq {x : BVExpr 32} {k : Nat} (n : Nat) (h : x.eval env = BitVec.ofNat 32 k) :
    (bump x n).eval env = BitVec.ofNat 32 (k+n) := by
  simp only [bump, BVExpr.eval_bin, BVBinOp.eval_add, BVExpr.eval_const, h, BitVec.ofNat_add]

def dispatch (s : State) : State := {s with dispatched := bump s.dispatched 1}

theorem dispatch_eq (h : Represents env ctx s t) :
    Represents env ctx (dispatch s) {t with dispatched := t.dispatched + 1} :=
  {h with dispatched := bump_eq 1 h.dispatched}

def restore (mask : Nat) (saved result : State) : State :=
  {result with registers := fun r =>
    if mask.testBit r.val then result.registers r else saved.registers r}

theorem restore_eq (mask : Nat) {u : State} {v : ReleaseMachine.State}
    (before : Represents env ctx s t) (after : Represents env ctx u v) :
    Represents env ctx (restore mask s u)
      {v with registers := fun r => if mask.testBit r.val then v.registers r else t.registers r} := by
  refine {after with registers := ?_}
  intro r
  simp only [restore]
  split
  · exact after.registers r
  · exact before.registers r

def move (selector n : Nat) (s : State) : Option (Nat × State) := do
  let slot := (selector-1)/2
  let previous ← s.ages[slot]?
  let next := if selector % 2 = 1 then ReleaseBatch.nextAge previous n else (n : Int)
  guard (0 ≤ next ∧ next < 2^32)
  return (next.toNat,{s with ages := s.ages.set slot next.toNat})

theorem move_eq (selector n : Nat) (h : Represents env ctx s t) :
    Option.Rel (fun x y => x.1 = y.1 ∧ Represents env ctx x.2 y.2)
      (move selector n s) (ReleaseMachine.moveCursor selector n t) := by
  unfold move ReleaseMachine.moveCursor
  rw [h.ages]
  have lift (o : Option Nat) : (liftM o : ReleaseMachine.Op Nat) t =
      o.map (fun i => (i,t)) := by cases o <;> rfl
  have current : (get : ReleaseMachine.Op ReleaseMachine.State) t = some (t,t) := rfl
  simp only [bind,StateT.bind,current,Option.bind_some,lift]
  cases t.ages[(selector-1)/2]? with
  | none => exact .none
  | some age =>
    simp only [Option.bind_some,Option.map_some,guard]
    let next := if selector % 2 = 1 then ReleaseBatch.nextAge age n else (n : Int)
    by_cases valid : 0 ≤ next ∧ next < 2^32 <;> unfold next at valid
    · simp only [if_pos valid]
      change Option.Rel _ (some (next.toNat,{s with ages := t.ages.set ((selector-1)/2) next.toNat}))
        (some (next.toNat,{t with ages := t.ages.set ((selector-1)/2) next.toNat}))
      exact .some ⟨rfl,{h with ages := rfl}⟩
    · simp only [if_neg valid]
      exact .none

def peek (id age : Nat) (s : State) : Option Value := do
  let b ← s.banks[id]?
  b.values.reverse[age]?

variable {args : Bytes}

theorem bank_eq (id : Nat) (h : RepresentsCode env ctx args s t) :
    ReleaseMachine.bank id t = s.banks[id]?.map (fun b => (b.read env,t)) := by
  simp only [ReleaseMachine.bank,← h.banks,List.getElem?_map]
  cases s.banks[id]? <;> rfl

theorem peek_eq (id age : Nat) (h : RepresentsCode env ctx args s t) :
    ReleaseMachine.peek id age t =
      (peek id age s).map (fun v => (readValue env v,t)) := by
  simp only [ReleaseMachine.peek,peek,bind,StateT.bind,bank_eq id h]
  cases s.banks[id]? with
  | none => rfl
  | some b =>
    simp only [Option.map_some,Option.bind_some,Bank.read,BankStorage.peek,← List.map_reverse,
      List.getElem?_map]
    cases b.values.reverse[age]? <;> rfl

def source (os : List Nat) (sel : UInt8) (s : State) : Option Value := do
  let i := sel.toNat
  if reg : i < 15 then return s.registers ⟨i,reg⟩
  if 16 ≤ i ∧ i < 32 then return [literal (i-16).toUInt8]
  if 32 ≤ i ∧ i < 48 then return List.replicate (RestrictedC.zeroLength i) (literal 0)
  if i = 48 then return [literal (← os.head?).toUInt8]
  guard (64 ≤ i ∧ i < 128)
  let id := (i-64)/8
  let mode := i%8
  if mode ≤ 5 then peek id mode s
  else
    let ordinal ← os.head?
    let b ← s.banks[id]?
    guard (ordinal < b.values.length)
    peek id (if mode = 6 then ordinal else b.values.length-1-ordinal) s

theorem source_eq (os : List Nat) (sel : UInt8) (h : RepresentsCode env ctx args s t) :
    ReleaseMachine.source os.head? sel t =
      (source os sel s).map (fun v => (readValue env v,t)) := by
  unfold source ReleaseMachine.source
  dsimp only
  split
  · exact congrArg (fun v => some (v,t)) (h.registers _).symm
  split
  · rfl
  split
  · simp only [pure,Option.map_some,readValue,List.map_replicate]
    rfl
  split
  · cases os.head? <;> rfl
  unfold guard
  split
  · rw [pure_bind,pure_bind]
    split
    · exact peek_eq _ _ h
    cases os.head? with
    | none => rfl
    | some i =>
      have lift : (liftM (some i) : ReleaseMachine.Op Nat) t = some (i,t) := rfl
      simp only [bind,StateT.bind,lift,Option.bind_some,bank_eq _ h]
      cases s.banks[(sel.toNat-64)/8]? with
      | none => rfl
      | some b =>
        simp only [Option.map_some,Option.bind_some,Bank.read,List.length_map]
        split
        · exact peek_eq _ _ h
        · rfl
  · rfl

end RegScript.NanoBase.Symbolic
