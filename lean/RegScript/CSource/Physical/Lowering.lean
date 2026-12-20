import RegScript.CSource.Physical.Segments
import RegScript.CSource.Physical.ToBank
import RegScript.CSource.Physical.FromBank
import RegScript.ReleaseOrdinary
import RegScript.CSourceDeclaredBankOps

namespace RegScript.CSource.Physical
open VM ReleaseWords EffectSimulation

def operand (ord : Option Nat) : Action ctx (ReleaseWords.operand (ReleaseMachine.effects ord)) :=
  ⟨ReleaseWords.operand (words ord),EffectSimulation.operand (words_sim ord)⟩

def number (ord : Option Nat) : Action ctx (readNumber (ReleaseMachine.effects ord)) :=
  ⟨readNumber (words ord), EffectSimulation.number (words_sim ord)⟩

def arithmetic (ord : Option Nat) (op : UInt8) (dst : Nat) :
    Action ctx (ReleaseArithmetic.execute (ReleaseMachine.effects ord) op dst) where
  run := ReleaseArithmetic.execute (words ord) op dst
  correct := by simp only [ReleaseArithmetic.execute_eq]; exact EffectSimulation.arithmetic (words_sim ord) op dst

def boundary (ord : Option Nat) (op : ReleaseBoundary.Op) (dst : Nat) :
    Action ctx (ReleaseBoundary.execute (ReleaseMachine.effects ord) op dst) where
  run := ReleaseBoundary.execute (words ord) op dst
  correct := by simp only [ReleaseBoundary.execute_eq]; exact EffectSimulation.boundary (words_sim ord) _ dst

def getCurve : Action ctx ReleaseMachine.getCurve := ⟨fun m => some (m.curve,m),fun _ => rfl⟩
def setCurve (d : Domain) : Action ctx (ReleaseMachine.setCurve d) :=
  ⟨fun m => some ((),{m with curve := d}),fun _ => rfl⟩
def getCache : Action ctx ReleaseMachine.getCache := ⟨fun m => some (m.cache,m),fun _ => rfl⟩
def changeCache (f : Sighash.Cache → Sighash.Cache) : Action ctx (ReleaseMachine.changeCache f) :=
  ⟨fun m => some ((),{m with cache := f m.cache}),fun _ => rfl⟩
def hashCount (n h : Nat) : Action ctx (ReleaseMachine.hashCount n h) :=
  ⟨fun m => some ((),{m with hashCalls := m.hashCalls.add n,hashBlocks := m.hashBlocks.add h}),fun _ => rfl⟩

open Lean Elab Tactic in
elab "guardBind" : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  let some spec := target.getAppArgs.back? | throwError "expected an action"
  unless spec.headBeta.getAppFn.isConstOf ``Bind.bind do
    throwError "expected a sequenced operation"

open Lean Elab Tactic in
elab "guardBranch" : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  let some spec := target.getAppArgs.back? | throwError "expected an action"
  let head := spec.headBeta.getAppFn
  let some name := head.constName? | throwError "expected a conditional or match"
  unless head.isConstOf ``ite || head.isConstOf ``dite || (toString name).contains "match_" do
    throwError "expected a conditional or match"

/-- Elaborate the existing opcode's monadic expression with certified
physical services. Unsupported effects leave an unsolved typing goal.
The generated machine runs the physical arm selected by that proof. -/
macro "opcodeStep" : tactic => `(tactic|
  first
    | exact codeByte
    | exact compactCode
    | exact compactStream
    | exact takeCode _
    | exact takeStream _
    | exact arithmetic _ _ _
    | exact boundary _ _ _
    | exact operand _
    | exact number _
    | exact source _ _
    | exact write _ _
    | exact debit _
    | exact peek _ _
    | exact readBank _ _
    | exact segments _
    | exact count _
    | exact getCurve
    | exact setCurve _
    | exact getCache
    | exact changeCache _
    | exact hashCount _ _
    | exact liftAction _
    | exact guardAction _
    | exact pureAction _
    | exact failAction
    | (guardBind; apply bindAction)
    | intro x
    | (guardBranch; split))

macro "opcodeSteps" : tactic => `(tactic| repeat' opcodeStep)

macro "normalizeOpcode" : tactic => `(tactic|
  simp only [ReleaseEffects.operand_eq,ReleaseEffects.choose_eq,ReleaseEffects.words_eq,ReleaseEffects.takeCode_eq,
    ReleaseEffects.compactCode_eq, ReleaseEffects.segments_eq,ReleaseMachine.input,ReleaseMachine.readValue,
    ReleaseMachine.effects,Bool.false_eq_true,↓reduceIte])

def bankAge (ord : Option Nat) (operand : UInt8) (ext : Nat) :
    Action ctx (DeclaredBankOps.age ord operand ext) := by
  unfold DeclaredBankOps.age RestrictedC.BankOpProgram.age
  dsimp only
  split
  · exact pureAction _
  · split
    · exact pureAction _
    · split
      · simp only [MemoryServices.source_eq]
        exact bindAction (source _ _) fun v => liftAction _
      · apply bindAction (liftAction ord); intro i
        split
        · exact pureAction _
        · split
          · split <;> first | exact pureAction _ | exact failAction
          · exact bindAction (guardAction _) fun _ => pureAction _

-- Use the action above as an atomic step. Reducing the age reader
-- during opcode search would unfold the entire imported C tree.
attribute [local irreducible] DeclaredBankOps.age

def bank (ord : Option Nat) (dst kind id : Nat) (arg : Option (UInt8 × Nat)) :
    Action ctx (DeclaredBankOps.bankOp ord dst kind id arg) := by
  unfold DeclaredBankOps.bankOp
  rw [DeclaredBankOps.program_eq]
  by_cases named : dst < 15
  case neg =>
    refine ⟨failure,?_⟩
    intro m
    simp [guard,named,StateT.bind,bind,failure]
    rfl
  apply bindAction (guardAction _); intro _
  apply bindAction (count id); intro n
  dsimp only
  split
  all_goals try simp only [MemoryServices.source_eq,MemoryServices.write_eq,MemoryServices.read_eq]
  all_goals repeat' first
    | exact bankAge _ _ _
    | exact readRegister ⟨dst,named⟩ _ _
    | exact popRegister ⟨dst,named⟩ _ _ _
    | exact pushRegister _ ⟨dst,named⟩ _ _ _
    | exact replaceRegister _ ⟨dst,named⟩ _ _ _
    | opcodeStep

end RegScript.CSource.Physical
