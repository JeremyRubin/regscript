import WalkExecFlow
import WalkExecStoreResult

/-! The code, caller and storage bounds remain fixed across instructions.
  Each new state reestablishes the live register file, bank reads,
  preservation mask and loop flag from the actual memory. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge ReleaseBatch Native.Execute

variable {s back : Cpu} {m a z : RAM} {work u : Work} {calls c : UInt32}
  {cur f : Suspended} {fs : List Suspended} {frames : List Saved} {ids : List Nat}
  {file final : Register → Bytes} {bs xs : Bytes} {b sel arg ord : UInt8}
  {cost ticks price n left depth : Nat} {out : Option FlowResult}
  {x : Prefix} {branch : BranchPrefix} {yes : Bool}

structure FlowContext where
  text : List Nat
  domain : Nat → Prop
  v : Registers
  caller : Registers
  pc : Nat
  site : Nat
  start : Nat
  owner : Nat
  program : Bytes
  count : Nat
  bytes : List Nat
  workspace : Nat
  slots : Nat
  width : Nat
  lengths : Nat
  storage : Nat
  banks : List ReleaseMachine.Bank
  l : Site
  policy : Nat
  take : Nat
  reader : Nat
  byte : Nat
  operand : Nat
  source : Nat
  writer : Nat
  cell : Nat
  code : ControlCode text bytes 0x1b4d0 site start l policy take reader
  linked : BranchCode text bytes 0x1b4d0 start reader
  blocks : VerifyBlocks text bytes 0x1b4d0 policy
  move : MoveCode text start byte policy
  handler : PolicyOp.Move.Linked text bytes policy operand source writer cell
  access : SourceOp.AccessCode (loadLinked text 0) source
  entry : DequeCaller domain v caller pc
  space : MoveSpace domain v (caller 11) program.length bytes.length workspace width
  arena : ArenaSpace domain v workspace slots width
  gap : workspace+workspaceSize slots width ≤ v 2-execStackDepth ∨ v 2+22576 ≤ workspace
  endPtr : workspace+(3080+15*width) < 2^64
  apart : WorkspaceSeparation workspace slots width (caller 11) program.length 0x1b4d0 bytes.length

variable {e : FlowContext}

abbrev FlowContext.atRange (e : FlowContext) (cur : Suspended) (fs : List Suspended)
    (frames : List Saved) (ids : List Nat) (s : Cpu) (m : RAM) (work : Work) (calls : UInt32) :=
  AtRange e.text e.domain s e.v e.caller e.pc e.site e.start e.owner e.program e.count
    0x1b4d0 e.bytes cur fs frames ids m work calls

structure FlowLive (e : FlowContext) (cur : Suspended) (fs : List Suspended)
    (frames : List Saved) (ids : List Nat) (s : Cpu) (m : RAM) (work : Work) (calls : UInt32)
    (file : Register → Bytes) : Prop where
  atOp : e.atRange cur fs frames ids s m work calls
  regs : CallRegisters e.v m e.workspace e.width file
  banks : MoveBanks e.domain e.v m e.workspace e.width e.lengths e.storage e.banks
  clear : readLE m 2 (e.v 2+10056) = 0
  idle : Inactive e.v m ids

theorem FlowLive.reads (live : FlowLive e cur fs frames ids s m work calls file) :
    OperandReads e.text e.domain e.v m file e.banks := by
  have := e.gap
  intro a t cpu fuel pc source selector ordinal
  exact OperandReads.sources (text := e.text) e.entry e.arena (by omega) e.endPtr live.regs
    (live.banks (RangeWrites.refl e.v m).store)

theorem FlowLive.stored {next : List Saved} {ords : List Nat}
    (live : FlowLive e cur fs frames ids s m work calls file)
    (writes : StoreWrites e.v e.workspace e.width a m)
    (walk : e.atRange f fs next ords back a u c)
    (regs : CallRegisters e.v a e.workspace e.width final) (idle : Inactive e.v a ords) :
    FlowLive e f fs next ords back a u c final := by
  refine ⟨walk, regs, ?_, writes.preserve e.entry e.space live.clear, idle⟩
  intro z later t r changed machine scratch
  exact live.banks (later.trans writes) changed machine scratch

theorem FlowLive.control {next : List Saved} {ords : List Nat}
    (live : FlowLive e cur fs frames ids s m work calls file)
    (writes : RangeWrites e.v a m)
    (walk : e.atRange f fs next ords back a u c) (idle : Inactive e.v a ords) :
    FlowLive e f fs next ords back a u c file := by
  have := e.gap
  exact live.stored writes.store walk
    (live.regs.afterControl e.arena e.entry (depth := writerDepth) (by omega) writes) idle

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
