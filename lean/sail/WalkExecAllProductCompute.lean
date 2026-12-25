import WalkExecAllProductEntry
import WalkExecAllProductModel
import ExecProductReadNumber
import ExecProductWrite

/-! Connect all product reads to live cells before changing either
  destination. The final state has consumed exactly the input bytes
  supplied by the scanner. -/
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

structure ProductLinks (text : List Nat) (product byte source writer : Nat) : Prop where
  entry : EntryCode (loadLinked text 0) product byte
  reads : ∀ arg : ProductOp.Operand, ReadCode (loadLinked text 0) product (product+arg.start) byte source
  convert : ∀ arg, NumberCode (loadLinked text 0) product arg
  multiply : ProductCode (loadLinked text 0) product
  carry : AccumulateCode (loadLinked text 0) product
  store : ProductOp.WriteCode (loadLinked text 0) product writer

def operands (kind l r c d : UInt8) : Bytes := l::r::ProductOp.inputs kind c d []

def ProductResult (e : Main) (k : Scope) (pos : Nat) (rest : Bytes) (s : Cpu) (w : Registers)
    (a : RAM) (work : Work) (calls : UInt32) (product : Nat) (b high : UInt8)
    (total : Option Nat) :=
  match total with
  | none => e.result none s
  | some n => ∃ t u m fuel,
    WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner ∧
    t 10 = e.v 10 ∧ t 13 = b.toNat%16 ∧ ReadStep e.v m a ∧
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
      work calls (k.reader e.activation e.dir pos rest) e.activation.stack ∧
    ProductOp.Context e.domain t u (e.start+523) m ∧
    u 20 = n%2^64 ∧ u 21 = n/2^64 ∧ readLE m 1 (ProductOp.base t+15) = high.toNat%16 ∧
    Link.AtPC e.text e.domain s fuel (product+228) u m

theorem ProductReady.compute {start : Nat}
    (ready : ProductReady e k start (l::r::ProductOp.inputs kind c d rest) s w a
      (bodyCost (Batch.unitCost work) (ProductOp.fee kind)) (calls+1) product b kind high)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b bs st s a z work calls cursor w)
    (origin : e.addr = 0x1b078)
    (control : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (packed : PackedCode e.text e.start byte policy slice product bank)
    (linked : ProductLinks e.text product byte source writer)
    (ctrl : Control e (Cells e lengths storage))
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (route : kind = 12 ∨ (176 ≤ kind.toNat ∧ kind.toNat ≤ 191 ∧ high = kind))
    (valid : ProductOp.destination kind high < 16) :
    ProductResult e k (start+(operands kind l r c d).length) rest s w a
      (bodyCost (Batch.unitCost work) (ProductOp.fee kind)) (calls+1) product b high
      (ProductOp.total (number st k.ids.head?) kind l r c d) := by
  obtain ⟨t, u, m, _, saved, machine, rd, op, dst, before, state, data, active, tag, step⟩ := ready
  have sp := saved.inner.top.trans saved.args.sp
  have := ctrl.entry.room
  have := ctrl.entry.machine
  have wire := data.apart
  unfold PolicyOp.base at wire
  have old := state
  rw [origin] at old
  have reads := ProductOp.readNumber (s := s) (m := m) (pc := e.start+523)
    (lookup := SourceOp.value st.registers st.banks k.ids.head?)
    linked.entry.toLayout packed.shared.leaf linked.reads linked.convert (by omega)
    data.above data.header data.wire (by unfold ProductOp.base; omega)
    (fun _ _ => paid.data.2.resolveProduct ctrl move access space before
      (paid.before.walk.2.ordinal paid.before.idle) sp rd machine old)
  obtain ⟨out, updates, result⟩ := linked.multiply.compute linked.carry move.image reads
    active op data.input step
  have same := productRead sp rd (updates.scratch active.stack.top)
  have next := saved.keep same.spills
  have changed : ReadStep e.v out a :=
    fun i room cursor fee => (same i (by omega) cursor).trans (before i (by omega) cursor fee)
  unfold ProductResult
  cases total : ProductOp.total (number st k.ids.head?) kind l r c d <;>
    unfold number at total <;> rw [total] at result
  · have status := productStatus packed next (fun _ _ => rfl) result
    exact paid.before.reject ⟨_, changed.range,
      (status.failed control.finish.status control.finish.image (by decide) (by decide)).free
        control.finish.status control.finish.exit control.finish.image⟩
  obtain ⟨_, q, ctx, low, upper, cursor, hit⟩ := result
  have highEq : ProductOp.destination kind high = high.toNat%16 := by
    unfold ProductOp.destination at valid ⊢
    split
    · rename_i yes
      rw [if_pos yes] at valid
      exact (Nat.mod_eq_of_lt valid).symm
    rename_i no
    rw [(route.resolve_left no).2.2]
  rw [highEq] at tag
  refine ⟨t, q, out, _, next, machine, dst, changed, ?_, ctx, low, upper,
    updates.high active.stack.top data.above tag, hit⟩
  have shape : l::r::ProductOp.inputs kind c d rest = operands kind l r c d ++ rest := by
    unfold operands ProductOp.inputs
    split <;> rfl
  rw [shape] at state
  apply readArgs (args := operands kind l r c d) state ctrl.entry origin space
    (fun i room cursor _ => same i (by omega) cursor)
  · exact state.budget.keep (fun i lo _ => same.field ctrl.entry i lo)
  have done := cursor.pos
  rw [rd, show e.v 2+10088+16 = e.v 2+10104 by omega, shape, List.length_append] at done
  exact done.trans (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
