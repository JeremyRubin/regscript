import WalkExecAllProductCompute
import WalkExecAllProductWrite
import WalkExecAllProductEffects

/-! Complete packed MUL and MULADD, including the two writes to
  possibly aliased destinations. Both reads and writes can fail. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge ProductOp

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor : Nat} {b kind high l r c d : UInt8}
  {work : Work} {calls : UInt32} {args bs rest : Bytes}
  {policy byte operand source writer cell product slice bank take reader : Nat}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem Control.packedProduct (ctrl : Control e (Cells e lengths storage))
    (origin : e.addr = 0x1bca0)
    (control : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (packed : PackedCode e.text e.start byte policy slice product bank)
    (linked : ProductLinks e.text product byte source writer)
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (model : ProductEffects effects) (write : StepWriter e lengths storage writer)
    (family : b.toNat / 16 = 11) (target : PackedPolicy.target kind = 384)
    (route : kind = 12 ∨ (176 ≤ kind.toNat ∧ kind.toNat ≤ 191 ∧ high = kind)) :
    OrdinaryStep e (Cells e lengths storage) effects defs k pos b
      (productArgs kind high l r c d) rest := by
  intro st s a z work calls cursor w paid
  have step := paid
  rw [productArgs.shape] at step
  obtain ⟨h, before, enter⟩ := step.enterPacked origin packed ctrl.entry space family target
    (by decide) (by omega) (overlong_route target (by decide) _)
  have start := step.productEntry origin control packed linked.entry ctrl.entry space before enter
  rw [model.run _ _ _ _ _ _ _ _ _ (dispatchState st) family route paid.data.2.clean]
  split
  · rename_i short
    rw [if_pos short] at start
    exact Link.ThroughMemory.done start
  rename_i enough
  rw [if_neg enough] at start
  have result := ProductReady.compute start paid origin control packed linked ctrl move
    access space route (by omega)
  change Run _ _ ((ProductOp.total (number st k.ids.head?) kind l r c d).bind fun n =>
    productWrite (dispatchState st) b high (ProductOp.fee kind) n) _
  cases total : ProductOp.total (number st k.ids.head?) kind l r c d <;> rw [total] at result
  · exact Link.ThroughMemory.done result
  rename_i n
  obtain ⟨t, u, m, _, saved, machine, dst, changed, state, ctx, lo, hi, tag, hit⟩ := result
  have posEq : pos+2+(highPrefix kind high).length+(operands kind l r c d).length =
      pos+1+(productArgs kind high l r c d).length := by
    simp only [operands, productArgs, List.length_cons, List.length_append]
    omega
  rw [posEq] at state
  have ready := paid.writeState (args := productArgs kind high l r c d) (rest := rest)
    (cost := ProductOp.fee kind) ctrl.entry space arena (by omega) changed state
  exact ready.product (total := n) (highByte := high) (b := b)
    packed control ctrl.entry space arena origin write linked.entry.toLayout linked.store
    saved machine dst ctx.toFrame ctx.machine ctx.dest lo hi tag hit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
