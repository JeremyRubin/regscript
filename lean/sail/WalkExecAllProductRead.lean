import WalkExecAllPairRead
import WalkExecAllBank
import ExecProductSource

/-! Register, bank and ordinal reads are all relative to the state
  before the product. The debit precedes the first numeric read. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge ProductOp

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor : Nat} {b kind high l r c d : UInt8}
  {work : Work} {calls : UInt32} {args bs rest : Bytes}
  {policy byte operand source writer cell product slice bank take reader : Nat}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem productRead {v : Registers} (sp : t 2+112 = v 2) (rd : t 11 = v 2+10088)
    (same : ProductOp.Scratch t m z) : PolicyRead v m z :=
  fun i stack pos => same i (by unfold ProductOp.base; omega) (by omega)

theorem Cells.resolveProduct {start : Nat} {sel : UInt8}
    (cells : Cells e lengths storage st a)
    (ctrl : Control e (Cells e lengths storage))
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (before : BeforeArgs e.v z a) (ord : currentOrdinal e.v a = k.ids.head?)
    (sp : t 2+112 = e.v 2) (rd : t 11 = e.v 2+10088) (machine : t 10 = e.v 10)
    (state : ExecutionState e.domain e.v z (e.caller 11) e.program e.dir.routines.length
      0x1bca0 e.bytes work calls (k.reader e.activation e.dir pos args) e.activation.stack) :
    Resolve e.text e.domain s t (e.start+481) start source z sel
      (SourceOp.value st.registers st.banks k.ids.head? sel) := by
  have reads : OperandReads e.text e.domain e.v a st.registers st.banks := ctrl.reads cells
  have := space.room
  have := space.rom
  intro mem u n same invoked next
  have view := productRead sp rd (same.scratch invoked.active.stack.top)
  have target := invoked.machine.trans machine
  have scratch : e.v 2-writerDepth ≤ u 12 ∧ u 12+16 ≤ e.v 2 := by
    rw [invoked.out, ProductOp.base]
    omega
  have input := state.operandInputs (depth := writerDepth) ctrl.entry move.constants
    (space.rom.imp (fun h => Nat.le_trans h (Nat.sub_le_sub_left
      (show writerDepth ≤ execStackDepth by decide) _)) And.left) view target scratch
  rw [before.ordinal ctrl.entry, ord] at input
  exact reads (view.range.trans before.control.range) target scratch move.select access move.image
    next invoked.args input

theorem productStatus {ok : Bool}
    (packed : PackedCode e.text e.start byte policy slice product bank)
    (saved : WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner)
    (same : WalkSpills e.v m h)
    (answer : PolicyOp.Answer e.text e.domain s t (e.start+481) m ok) :
    AtStatus e.text e.domain s e.v e.caller e.pc m e.site e.owner (stepStatus ok.toNat) := by
  obtain ⟨_, _, kept, status, done⟩ := answer
  rw [← status]
  exact (saved.keep same).packedReturn (route := 384) packed kept done

theorem productStack
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (saved : WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner)
    (call : PackedCall e.domain w t (e.site+216) (e.start+481) b kind h) :
    ProductOp.Stack e.domain t (e.start+481) := by
  have := call.top.trans saved.args.sp
  have := entry.low
  refine ⟨call.fits, call.resume, by omega, ?_⟩
  intro i lo hi
  unfold ProductOp.base at lo hi
  exact entry.stack i (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
