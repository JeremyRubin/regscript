import RegScript.CSource.Physical.ActiveChain
import RegScript.CSource.Physical.ActiveDispatch
import RegScript.CSource.Physical.ActiveTrim
import RegScript.CSource.Physical.ActivePath
import RegScript.CSource.Physical.ActiveVectors
import RegScript.CSource.Batch.Services

namespace RegScript.CSource.Physical
open VM Extensions
open ReleaseMachine (Host)
open ReleaseControl (Directory Projects)

variable {ctx : Invocation}

private def regionId : Action ctx Extensions.region := by
  unfold Extensions.region
  apply bindAction codeByte; intro id
  apply bindAction (guardAction _); intro _
  exact pureAction _

private def txRead (tx : TxGet.Context) (ord : Option Nat) (dst : Nat) :
    Action ctx (Extensions.txGet tx ord dst) := by
  unfold Extensions.txGet
  apply bindAction codeByte; intro field
  apply bindAction (liftAction _); intro selector
  cases selector with
  | direct field =>
    dsimp only
    opcodeSteps
  | indexed field =>
    dsimp only
    apply bindAction (number ord); intro index
    opcodeSteps

private def perform (tx : TxGet.Context) (host : Host) (ord : Option Nat) (dst : Nat)
    (op : Extensions.Opcode) : Action ctx (op.perform tx host ord dst) := by
  cases op <;> unfold Extensions.Opcode.perform
  case trim => exact ActiveBank.trim ord
  case loadPath =>
    apply bindAction regionId; intro id
    apply bindAction (number ord); intro n
    exact ActiveBank.loadPath tx id n.toNat
  case txGet => exact txRead tx ord dst
  case stream => exact ActiveVectors.stream dst ord
  case join => exact ActiveVectors.join dst ord
  case chain => exact activeChain host none trivial ord dst
  case tapBranch =>
    apply bindAction codeByte; intro _
    apply bindAction codeByte; intro sel
    apply bindAction (source ord sel); intro node
    apply bindAction regionId; intro id
    apply bindAction (number ord); intro n
    split
    · exact ActiveBank.tapBranch _ node id n.toNat
    · exact failAction
  case initial =>
    apply bindAction codeByte; intro id
    apply bindAction (liftAction _); intro value
    exact write dst value

private def framed {spec : ReleaseMachine.Op Unit} (op : Action ctx spec) (args : Bytes)
    (m : Machine ctx) : Option (Machine ctx) := do
  let (_,next) ← op.run {m with code := args}
  guard next.code.isEmpty
  return next

private theorem framed_eq {spec : ReleaseMachine.Op Unit} (op : Action ctx spec)
    (args : Bytes) (m : Machine ctx) :
    (framed op args m).map view = ReleaseMachine.framed spec args (view m) := by
  unfold framed ReleaseMachine.framed
  change _ = (spec (view {m with code := args})).bind _
  rw [← op.correct]
  cases result : op.run {m with code := args} with
  | none => rfl
  | some pair =>
    obtain ⟨_,next⟩ := pair
    by_cases h : next.code = [] <;> simp [view,guard,h,failure]

private def activeOrdinary (tx : TxGet.Context) (host : Host)
    (ords : List Nat) (offset : Nat) (header : UInt8) (args : Bytes) :
    Machine ctx → Option (Machine ctx) :=
  match ActiveDispatch.opcode header args with
  | some op =>
    match op.operands args with
    | some fields => framed (perform tx host ords.head? (header.toNat % 16) op) fields
    | none => fun _ => none
  | none =>
    match Extensions.Packing.operands header args with
    | some (h, operands) => ordinary host ords offset h operands
    | none => fun _ => none

private theorem activeOrdinary_eq (tx : TxGet.Context) (host : Host)
    (ords : List Nat) (offset : Nat) (header : UInt8) (args : Bytes) (m : Machine ctx) :
    (activeOrdinary tx host ords offset header args m).map view =
      (Extensions.services tx host).ordinary ords offset header args (view m) := by
  simp only [activeOrdinary,ActiveDispatch.opcode_eq,Extensions.services]
  cases Extensions.opcode header args with
  | some op =>
    dsimp only
    cases op.operands args with
    | none => rfl
    | some fields => exact framed_eq _ _ m
  | none =>
    cases Extensions.Packing.operands header args with
    | none => rfl
    | some pair =>
      obtain ⟨h,operands⟩ := pair
      dsimp only
      rw [← ReleaseMachine.sourceOrdinary_eq]
      exact ordinary_eq _ _ _ _ _ _

def activeEffects (tx : TxGet.Context) (host : Host) : ReleaseControl.Effects (Machine ctx) :=
  {effects host with ordinary := activeOrdinary tx host}

theorem activeProjects (tx : TxGet.Context) (host : Host) :
    Projects (view (ctx := ctx)) (activeEffects tx host) (Extensions.services tx host) := by
  have base := projects (ctx := ctx) host
  refine ⟨base.debit,base.dispatch,?_,?_,base.peek,activeOrdinary_eq tx host,?_,
    base.routine,base.move,base.restore⟩
  · intro ords sel m
    have step := base.source ords sel m
    change _ = MemoryServices.source ords.head? sel (view m) at step
    rw [MemoryServices.source_eq] at step
    exact step
  · intro dst value m
    have step := base.write dst value m
    change _ = (MemoryServices.write dst value (view m)).map Prod.snd at step
    rw [MemoryServices.write_eq] at step
    exact step
  · intro ords dst kind id age m
    have step := base.bank ords dst kind id age m
    change _ = (DeclaredBankOps.bankOp ords.head? dst kind id age (view m)).map Prod.snd at step
    rw [DeclaredBankOps.bankOp_eq] at step
    exact step

/-- Relocate both main and routine operations against their own code
ranges only after choosing the active instruction services. -/
def activeEngine (tx : TxGet.Context) (d : Directory) (host : Host) :
    ReleaseControl.Effects (Machine ctx) :=
  (activeEffects tx host).located d

theorem activeEngine_projects (tx : TxGet.Context) (d : Directory) (host : Host) :
    Projects (view (ctx := ctx)) (activeEngine tx d host) ((Extensions.services tx host).located d) :=
  (activeProjects tx host).located d

theorem activeEngine_cells (tx : TxGet.Context) (d : Directory) (host : Host) :
    let e := activeEngine (ctx := ctx) tx d host
    BatchCursor.CellServices e.move e.peek e.debit e.write :=
  cell_services (ctx := ctx) host

end RegScript.CSource.Physical
