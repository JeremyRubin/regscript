import WalkExecAllSliceRead
import WalkExecAllWritePrepare

/-! Reject invalid widths, missing ordinals and short budgets through the
  caller's actual return site. A paid read advances exactly once and
  establishes the state shared by both data sources. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc off start : Nat}
  {b kind : UInt8} {f : ReleaseSliceFields.Fields} {form : ReleaseSliceFields.Form}
  {work : Work} {calls : UInt32} {args raw rest xs : Bytes}
  {policy byte operand source writer cell product slice bank take reader : Nat}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

structure SliceReads (text : List Nat) (slice take : Nat) : Prop where
  entry : SliceOp.EntryCode (loadLinked text 0) slice take
  leaf : Link.Leaf text take rsTakeBytes
  fields : SliceOp.DecodeCode (loadLinked text 0) slice
  charge : SliceOp.ChargeCode (loadLinked text 0) slice

def SliceReady (e : Main) (k : Scope) (pos : Nat) (b : UInt8) (rest : Bytes) (s : Cpu)
    (t : Registers) (pc slice : Nat) (a : RAM) (work : Work) (calls : UInt32)
    (f : ReleaseSliceFields.Fields) (off : Nat) :=
  ∃ m n u, SliceCaller e t pc b m ∧ ReadStep e.v m a ∧
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes (bodyCost work (VM.units f.width)) calls (k.reader e.activation e.dir pos rest) e.activation.stack ∧
    SliceOp.Charged e.domain t u pc m f off ∧ Link.AtPC e.text e.domain s n (slice+199) u m

theorem SliceEntry.charge
    (initial : SliceEntry e k start b form raw rest s t pc slice m work calls)
    (origin : e.addr = 0x1bca0)
    (control : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (linked : SliceReads e.text slice take)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (nonnull : e.caller 11 ≠ 0)
    (size : raw.length = SliceOp.spanSize form raw)
    (decoded : SliceOp.decodeWire form raw = some f)
    (before : BeforeArgs e.v m a) (ord : currentOrdinal e.v a = k.ids.head?) :
    let failure := FailedRange e.text e.domain s e.v e.caller e.pc a e.site e.owner
    if SliceOp.invalid form (raw.headD 0) f then failure else
    match f.offset k.ids.head? with
    | none => failure
    | some i =>
      if f.width = 0 ∨ 520 < f.width ∨ work.remaining.toNat < VM.units f.width then failure
      else SliceReady e k (start+raw.length) b rest s t pc slice a work calls f i := by
  obtain ⟨_, _, z, same, cursor, active, fields, tag, hit⟩ :=
    initial.read linked.entry linked.fields linked.leaf entry space nonnull size decoded
  have machine := (initial.caller.machineData entry initial.state.budget).keep (a := z)
    (fun i lo _ => same.field entry i (by rw [initial.caller.machine] at lo; exact lo))
  have ordinal : (if readLE z 1 (t 10+65) = 0 then none else some (readLE z 1 (t 10+64))) =
      k.ids.head? := by
    rw [initial.caller.machine]
    exact (policyOrdinal same entry).trans ((before.ordinal entry).trans ord)
  have bounds := SliceBounds.decode decoded
  have result := linked.charge.run linked.entry.toLayout linked.leaf.toImage hit active fields
    initial.tag tag machine ordinal bounds.start bounds.length bounds.width
  have reject (answer : PolicyOp.Answer e.text e.domain s t pc z false) :
      FailedRange e.text e.domain s e.v e.caller e.pc a e.site e.owner := by
    have status := initial.caller.status same.spills answer
    exact ⟨_, same.range.trans before.control.range,
      (status.failed control.finish.status control.finish.image (by decide) (by decide)).free
        control.finish.status control.finish.exit control.finish.image⟩
  dsimp only
  split
  · rename_i alias
    rw [if_pos alias] at result
    exact reject result
  rename_i valid
  rw [if_neg valid] at result
  cases offset : f.offset k.ids.head? <;> rw [offset] at result
  · exact reject result
  rename_i i
  dsimp only at result ⊢
  split
  · rename_i fail
    rw [if_pos fail] at result
    exact reject result
  rename_i ok
  rw [if_neg ok] at result
  obtain ⟨n, u, paid, next⟩ := result
  let cost := bodyCost work (VM.units f.width)
  have charged : MeterWrites e.v (receipt t z cost) z := by
    intro j apart
    exact receipt_outside _ _ _ _ (by rw [initial.caller.machine]; omega)
  have changes : ReadStep e.v (receipt t z cost) m :=
    fun j stack pos fee => (charged j fee).trans (same j (by omega) pos)
  refine ⟨_, n, u, (initial.caller.keep same.spills).keep (charged.spills entry),
    fun j stack pos fee => (changes j stack pos fee).trans (before j (by omega) pos fee),
    ?_, paid, next⟩
  apply readArgs initial.state entry origin space changes
  · exact (initial.state.budget.keep (fun j lo _ => same.field entry j lo)).receipt
      initial.caller.machine cost
  exact (read_same _ _ (fun j _ hi => charged.stack entry j (by omega))).trans cursor

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
