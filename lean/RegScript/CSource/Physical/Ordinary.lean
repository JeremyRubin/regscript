import RegScript.CSource.Physical.Policy

namespace RegScript.CSource.Physical
open VM
open ReleaseMachine (Host)

def slice (ord : Option Nat) (dst : Nat) : Action total (ReleaseMachine.slice true ord dst) := by
  unfold ReleaseMachine.slice
  normalizeOpcode
  opcodeSteps

def digits (ord : Option Nat) (dst : Nat) : Action total (ReleaseMachine.digits true ord dst) := by
  unfold ReleaseMachine.digits
  normalizeOpcode
  opcodeSteps

def joinBits (ord : Option Nat) (dst : Nat) : Action total (ReleaseMachine.joinBits true ord dst) := by
  unfold ReleaseMachine.joinBits ReleaseMachine.joinChecked
  normalizeOpcode
  opcodeSteps

def sumAbs (ord : Option Nat) (dst : Nat) : Action total (ReleaseMachine.sumAbs true ord dst) := by
  unfold ReleaseMachine.sumAbs
  normalizeOpcode
  opcodeSteps

def verifyEqual (ord : Option Nat) (dst : Nat) : Action total (ReleaseMachine.verifyEqual true ord dst) := by
  unfold ReleaseMachine.verifyEqual
  normalizeOpcode
  opcodeSteps

def sigHash (host : Host) (ord : Option Nat) (dst : Nat) :
    Action total (ReleaseMachine.sigHash true host ord dst) := by
  unfold ReleaseMachine.sigHash
  normalizeOpcode
  opcodeSteps

-- Opcode search only needs the values passed to debit and hashCount.
-- Keep it from normalizing the entire Clang reader during unification.
attribute [local irreducible] Price.run Price.pad

def hashVector (host : Host) (ord : Option Nat) (dst : Nat) :
    Action total (ReleaseMachine.hashVector true host ord dst) := by
  unfold ReleaseMachine.hashVector
  normalizeOpcode
  opcodeSteps

def chain (host : Host) (ord : Option Nat) (dst : Nat) :
    Action total (ReleaseMachine.chain true (Price.chain .word64) host ord dst) := by
  unfold ReleaseMachine.chain ReleaseMachine.withIndex
  normalizeOpcode
  simp only [HashChain.counter_eq, HashChain.size_eq, HashChain.layout, HashVector.total_eq]
  opcodeSteps

set_option maxHeartbeats 900000 in
def path (host : Host) (ord : Option Nat) (dst : Nat) :
    Action total (ReleaseMachine.path true (Price.path .word64) host ord dst) := by
  unfold ReleaseMachine.path ReleaseMachine.withIndex
  normalizeOpcode
  simp only [HashPath.inputs, HashPath.first.2, HashPath.width_eq, HashPath.size_eq,
    HashPath.parent_eq, HashPath.depth_eq, HashPath.leaf_eq]
  opcodeSteps

def base (host : Host) (ord : Option Nat) (dst : Nat) (t : BaseExec.Target) :
    Action total (ReleaseMachine.baseTarget true host ord dst t) := by
  cases t with
  | read =>
    unfold ReleaseMachine.baseTarget
    normalizeOpcode
    opcodeSteps
  | reject => exact failAction
  | helper helper =>
    cases helper with
    | slice => exact slice _ _
    | digits => exact digits _ _
    | joinBits => exact joinBits _ _
    | sumAbs => exact sumAbs _ _
    | verifyEqual => exact verifyEqual _ _
    | sighash => exact sigHash _ _ _
    | join =>
      unfold ReleaseMachine.baseTarget
      normalizeOpcode
      opcodeSteps
    | hash op =>
      by_cases size : op < 16
      · cases route : HashExec.route op with
        | none => simpa only [ReleaseMachine.baseTarget,size,↓reduceDIte,↓reduceIte,route] using (failAction (total := total) (α := Unit))
        | some tag =>
          cases tag with
          | vector => simpa only [ReleaseMachine.baseTarget,size,↓reduceDIte,↓reduceIte,route] using (hashVector (total := total) host ord dst)
          | path => simpa only [ReleaseMachine.baseTarget,size,↓reduceDIte,↓reduceIte,route] using (path (total := total) host ord dst)
          | chain => simpa only [ReleaseMachine.baseTarget,size,↓reduceDIte,↓reduceIte,route] using (chain (total := total) host ord dst)
      · simpa only [ReleaseMachine.baseTarget,size,↓reduceDIte] using (failAction (total := total) (α := Unit))

def execute (host : Host) (ords : List Nat) (off : Nat) (head : UInt8) :
    Action total (ReleaseMachine.execute true host ords off head) := by
  unfold ReleaseMachine.execute
  dsimp only [↓reduceIte]
  split
  · exact policy _ _ _ _
  · exact base _ _ _ _

def ordinary (host : Host) (ords : List Nat) (off : Nat) (head : UInt8) (args : Bytes)
    (m : Machine total) : Option (Machine total) := do
  let (_,next) ← (execute host ords off head).run {m with code := args}
  guard next.code.isEmpty
  return next

theorem ordinary_eq (host : Host) (ords : List Nat) (off : Nat) (head : UInt8) (args : Bytes)
    (m : Machine total) :
    (ordinary host ords off head args m).map view = ReleaseMachine.sourceOrdinary host ords off head args (view m) := by
  have correct := (execute host ords off head).correct {m with code := args}
  unfold ordinary ReleaseMachine.sourceOrdinary ReleaseMachine.framed
  change _ = ((ReleaseMachine.execute true host ords off head) (view {m with code := args})).bind _
  rw [←correct]
  cases result : (execute host ords off head).run {m with code := args} with
  | none => rfl
  | some pair =>
    obtain ⟨_,next⟩ := pair
    by_cases h : next.code = [] <;> simp [view,guard,h,failure]

end RegScript.CSource.Physical
