import RegScript.CSource.Physical.Policy
import RegScript.CSource.Physical.Compare
import RegScript.CSource.Physical.Digits
import RegScript.CSource.Physical.Slice
import RegScript.CSource.Physical.Reduction
import RegScript.CSource.Physical.Chain
import RegScript.CSource.Physical.Vector
import RegScript.CSource.Physical.Path
import RegScript.CSource.Physical.Sighash

namespace RegScript.CSource.Physical
open VM
open ReleaseMachine (Host)

def joinBits (ord : Option Nat) (dst : Nat) : Action ctx (ReleaseMachine.joinBits true ord dst) := by
  unfold ReleaseMachine.joinBits ReleaseMachine.joinChecked
  normalizeOpcode
  apply withPair ord
  intro high low _ _
  opcodeSteps

def hashVector (host : Host) (ord : Option Nat) (dst : Nat) :
    Action ctx (ReleaseMachine.hashVector true host ord dst) :=
  ⟨Vector.run host ord dst,Vector.correct host ord dst⟩

def base (host : Host) (ord : Option Nat) (offset dst : Nat) (t : BaseExec.Target) :
    Action ctx (ReleaseMachine.baseTarget true host ord offset dst t) := by
  cases t with
  | read =>
    unfold ReleaseMachine.baseTarget
    normalizeOpcode
    opcodeSteps
  | reject => exact failAction
  | helper helper =>
    cases helper with
    | slice => exact slice _ _ _ _
    | digits => exact digits _ _
    | joinBits => exact joinBits _ _
    | reduce => exact reduceBytes _ _
    | verifyEqual => exact verifyEqual _ _
    | sighash => exact sigHash _ _ _ _
    | join =>
      unfold ReleaseMachine.baseTarget
      normalizeOpcode
      opcodeSteps
    | hash op =>
      by_cases size : op < 16
      · cases route : HashExec.route op with
        | none => simpa only [ReleaseMachine.baseTarget,size,↓reduceDIte,↓reduceIte,route] using (failAction (ctx := ctx) (α := Unit))
        | some tag =>
          cases tag with
          | vector => simpa only [ReleaseMachine.baseTarget,size,↓reduceDIte,↓reduceIte,route] using (hashVector (ctx := ctx) host ord dst)
          | path => simpa only [ReleaseMachine.baseTarget,size,↓reduceDIte,↓reduceIte,route] using (path (ctx := ctx) host ord dst)
          | chain => simpa only [ReleaseMachine.baseTarget,size,↓reduceDIte,↓reduceIte,route] using (chain (ctx := ctx) host none trivial ord dst)
      · simpa only [ReleaseMachine.baseTarget,size,↓reduceDIte] using (failAction (ctx := ctx) (α := Unit))

def specialString (dst : Nat) : Action ctx (ReleaseMachine.specialString true dst) := by
  unfold ReleaseMachine.specialString
  normalizeOpcode
  opcodeSteps

def constant (host : Host) (ords : List Nat) (dst : Nat) :
    Action ctx (ReleaseMachine.constant true host ords dst) where
  run m := if m.code.head? = some 255 then (specialString dst).run m
    else (policyArm host ords 0 dst .literal).run m
  correct := by
    intro m
    unfold ReleaseMachine.constant
    have code : (view m).code = m.code := rfl
    by_cases escape : m.code.head? = some 255 <;> simp only [code,escape,↓reduceIte]
    · exact (specialString dst).correct m
    · exact (policyArm host ords 0 dst .literal).correct m

def execute (host : Host) (ords : List Nat) (off : Nat) (head : UInt8) :
    Action ctx (ReleaseMachine.sourceExecute host ords off head) := by
  unfold ReleaseMachine.sourceExecute HeaderProgram.ordinary
  dsimp only
  split
  · exact policy _ _ _ _
  · split
    · exact constant _ _ _
    · split
      · split
        · exact policyArm _ _ _ _ _
        · exact failAction
      · exact base _ _ _ _ _

def ordinary (host : Host) (ords : List Nat) (off : Nat) (head : UInt8) (args : Bytes)
    (m : Machine ctx) : Option (Machine ctx) := do
  let (_,next) ← (execute host ords off head).run {m with code := args}
  guard next.code.isEmpty
  return next

theorem ordinary_eq (host : Host) (ords : List Nat) (off : Nat) (head : UInt8) (args : Bytes)
    (m : Machine ctx) :
    (ordinary host ords off head args m).map view = ReleaseMachine.sourceOrdinary host ords off head args (view m) := by
  have correct := (execute host ords off head).correct {m with code := args}
  unfold ordinary ReleaseMachine.sourceOrdinary ReleaseMachine.framed
  change _ = ((ReleaseMachine.sourceExecute host ords off head) (view {m with code := args})).bind _
  rw [←correct]
  cases result : (execute host ords off head).run {m with code := args} with
  | none => rfl
  | some pair =>
    obtain ⟨_,next⟩ := pair
    by_cases h : next.code = [] <;> simp [view,guard,h,failure]

end RegScript.CSource.Physical
