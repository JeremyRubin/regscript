import WalkExecAllProductRead
import WalkExecAllLiteralMemory
import ExecProductEntry

/-! The packed product takes the high destination from the kind or
  from the first operand byte. Both paths join the source reader with
  the product fee already recorded in the live execution state. -/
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

def highPrefix (kind high : UInt8) : Bytes := if kind = 12 then [high] else []

def ProductReady (e : Main) (k : Scope) (pos : Nat) (bs : Bytes) (s : Cpu) (w : Registers)
    (a : RAM) (work : Work) (calls : UInt32) (product : Nat) (b kind high : UInt8) :=
  ∃ t u m fuel,
    WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner ∧
    t 10 = e.v 10 ∧ t 11 = e.v 2+10088 ∧ t 12 = kind.toNat ∧ t 13 = b.toNat%16 ∧
    BeforeArgs e.v m a ∧
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
      work calls (k.reader e.activation e.dir pos bs) e.activation.stack ∧
    PolicyInputs e.domain t m (e.caller 11+(e.activation.origin e.dir)) (pos+bs.length) e.bytes.length bs ∧
    Active e.domain t u (e.start+523) m ∧
    readLE m 1 (ProductOp.base t+15) = ProductOp.destination kind high ∧
    Link.AtPC e.text e.domain s fuel (product+38) u m

theorem Paid.productEntry
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (kind::(highPrefix kind high ++ bs)) st s a z work calls cursor w)
    (origin : e.addr = 0x1b078)
    (control : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (packed : PackedCode e.text e.start byte policy slice product bank)
    (code : EntryCode (loadLinked e.text 0) product byte)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (before : BeforeArgs e.v h a)
    (enter : PackedEntry e 454 product k pos b kind (highPrefix kind high ++ bs) s w h
      (Batch.unitCost work) (calls+1)) :
    if 16 ≤ ProductOp.destination kind high ∨ (dispatchState st).remaining < ProductOp.fee kind then
      e.result none s
    else ProductReady e k (pos+2+(highPrefix kind high).length) bs s w a
      (bodyCost (Batch.unitCost work) (ProductOp.fee kind)) (calls+1) product b kind high := by
  obtain ⟨_, _, _, t, saved, call, state, args, hit⟩ := enter
  change PackedCall e.domain w t (e.site+214) (e.start+523) b kind h at call
  have stack := productStack entry saved call
  have machine := call.verifyMachine entry saved state.budget
  have sp := call.top.trans saved.args.sp
  have rd := call.reader.trans saved.call.reader
  have target := call.machine.trans saved.call.machine
  have wire := args.apart
  unfold PolicyOp.base at wire
  have := state.outside.2
  have stop := state.driver.bounds.2
  simp only [Scope.reader] at stop wire
  have shape : highPrefix kind high ++ bs = if kind = 12 then high::bs else bs := by
    unfold highPrefix
    split <;> rfl
  have input := args.input
  conv at input => arg 5; rw [shape]
  obtain ⟨r, same, result⟩ := code.run packed.shared.leaf hit stack call.kind machine
    args.header args.above args.below args.wire input
    (by simp only [Scope.reader, ProductOp.base]; omega) (by simp only [Scope.reader]; omega)
  have kept := productRead sp rd same
  have change : BeforeArgs e.v r h := fun i room cursor _ => same i
    (by unfold ProductOp.base; omega) (by omega)
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  split
  · rename_i bad
    rw [if_pos (by omega)] at result
    have status := productStatus packed saved kept.spills result
    exact paid.before.reject ⟨_, (change.trans before).control.range,
      (status.failed control.finish.status control.finish.image (by decide) (by decide)).free
        control.finish.status control.finish.exit control.finish.image⟩
  rename_i valid
  rw [if_neg (by omega)] at result
  obtain ⟨_, u, active, tail, tag, next⟩ := result
  let cost := bodyCost (Batch.unitCost work) (ProductOp.fee kind)
  have receiptSame : MeterWrites e.v (receipt t r cost) r :=
    fun i away => receipt_outside _ _ _ _ (by omega)
  have updates : BeforeArgs e.v (receipt t r cost) h :=
    fun i room cursor fee => (receiptSame i fee).trans (change i room cursor fee)
  have len : (k.reader e.activation e.dir (pos+2) (highPrefix kind high ++ bs)).len =
      pos+2+(highPrefix kind high).length+bs.length := by
    simp [Scope.reader, Nat.add_assoc]
  rw [len] at tail
  refine ⟨t, u, _, _, (saved.keep kept.spills).keep (receiptSame.spills entry),
    target, rd, call.kind, call.dst, updates.trans before, ?_,
    ⟨args.header, args.above, args.below, len ▸ args.wire, tail, len ▸ args.apart, args.rom⟩,
    active, tag, next⟩
  apply readArgs (args := highPrefix kind high) state entry origin space
    (fun i room cursor fee => updates i (by omega) cursor fee)
  · exact (state.budget.keep (fun i lo _ => kept.field entry i lo)).receipt target cost
  have done := tail.pos
  rw [rd, show e.v 2+10088+16 = e.v 2+10104 by omega] at done
  exact done.trans (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
