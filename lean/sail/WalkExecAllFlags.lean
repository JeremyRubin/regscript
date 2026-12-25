import WalkExecAllControl
import WalkExecVerifyRun
import WalkExecMeteredCost

/-! Read one byte after the paid header, then resume the same scope.
  Both reserved effects and VERIFY leave the source values intact. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl
open Verifier CSource.Charge Native.Execute

variable {e : Main} {k : Scope} {pos cursor : Nat} {rest : Bytes}
  {s : Cpu} {a z m : RAM} {w : Registers} {work : Work} {calls : UInt32} {st : State}
  {effects : ReleaseControl.Effects State} {defs : List Routine} {data : Payload}
  {l : BatchId.Site} {policy take reader : Nat} {b sel : UInt8}

theorem Scope.afterByte {activation : Activation} {dir : ReleaseControl.Directory} {program : Bytes}
    (head : (k.reader activation dir pos (b::rest)).rest program = b::rest) :
    (k.reader activation dir pos (b::rest)).afterId program = k.reader activation dir (pos+1) rest := by
  unfold Suspended.afterId
  rw [head]
  simp [Scope.reader, Nat.add_assoc, Nat.add_comm 1]

private theorem Paid.resumeFlag {cost : Nat}
    (paid : Paid e (invariant e data) k pos b (sel::rest) st s a z work calls cursor w)
    (ctrl : Control e data) (driver : DriverCode e.text e.site e.start l)
    (enough : cost ≤ st.remaining) (writes : ReadStep e.v m z)
    (status : AtStatus e.text e.domain s e.v e.caller e.pc m e.site e.owner 3)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes (bodyCost work cost) (calls+1)
      (((k.reader e.activation e.dir pos (b::sel::rest)).afterId e.program).afterId e.program) e.activation.stack) :
    e.live (invariant e data) k (pos+2) rest (chargedState st cost 1) s := by
  have done : ReadStep e.v m a :=
    fun i sp pos fee => (writes i sp pos fee).trans (paid.writes i (by omega) pos fee)
  have arg := Suspended.rest_after paid.before.head
  rw [Scope.afterByte paid.before.head] at state arg
  have head := Suspended.rest_after arg
  rw [Scope.afterByte arg] at state head
  have next := status.more driver.status driver.image
  exact ctrl.advance (parent := k) (j := pos+2) (rest := rest) paid.before paid.data.2
    done.range enough ⟨next.cursor driver ctrl.entry state,
      paid.frames.read ctrl.entry writes rfl⟩ paid.before.root paid.data.1 head
    (done.inactive ctrl.entry paid.before.idle)

variable (ctrl : Control e data)
  (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
  (space : PolicySpace e.domain e.v (e.caller 11) e.program.length e.addr e.bytes.length)
  (clean : ∀ {st a}, data st a → st.code = [])

include ctrl code space clean

theorem Control.reserved (model : ReservedEffects effects) (kind : IsReserved b) :
    PaidStep e (invariant e data) effects defs k pos b (sel::rest)
      (effects.ordinary k.ids pos b [sel]) (e.live (invariant e data) k (pos+2) rest) := by
  intro st s a z work calls cursor w paid
  have positive := paid.funded
  rw [paid.before.balance] at positive
  obtain ⟨m, same, status, state⟩ := paid.op.reserved code.layout code.effect code.reserve
    ctrl.entry space kind (Suspended.rest_after paid.before.head)
  have writes : ReadStep e.v m z := fun i sp pos _ => same i (by omega) pos
  rw [model _ _ _ _ _ kind]
  have eq : {dispatchState st with code := []} = chargedState st 1 1 := by
    rw [← clean paid.data.2]
    rfl
  rw [eq]
  exact .done (paid.resumeFlag ctrl code.driver (by omega) writes status state)

theorem Control.verify (linked : VerifyBlocks e.text e.bytes e.addr policy)
    (model : VerifyEffects effects) :
    PaidStep e (invariant e data) effects defs k pos 0x52 (sel::rest)
      (effects.ordinary k.ids pos 0x52 [sel]) (e.live (invariant e data) k (pos+2) rest) := by
  intro st s a z work calls cursor w paid
  have positive := paid.funded
  rw [paid.before.balance] at positive
  have read : OperandReads e.text e.domain e.v z st.registers st.banks :=
    OperandReads.keep (ctrl.reads paid.data.2) paid.writes.control.range
  obtain ⟨m, result⟩ := paid.op.verify code linked ctrl.entry space
    (Suspended.rest_after paid.before.head) read
  rw [paid.writes.ordinal ctrl.entry, paid.before.walk.2.ordinal paid.before.idle,
    verifyFunded, unit_remaining paid.funded, paid.before.balance] at result
  rw [model _ _ _ (dispatchState st) (clean (st := st) paid.data.2)]
  change Run _ _ ((verifyCost (SourceOp.value st.registers st.banks k.ids.head? sel)).bind
    (fun n => meteredCost n 0 (dispatchState st))) _
  cases charge : verifyCost (SourceOp.value st.registers st.banks k.ids.head? sel) with
  | none =>
    rw [charge] at result
    exact Link.ThroughMemory.done (paid.before.reject
      ⟨m, result.1.trans paid.writes.control.range, result.2⟩)
  | some n =>
    simp only [charge, bind, Option.bind_some] at result
    rw [Option.bind_some, meteredCost]
    split
    · rename_i enough
      change n ≤ st.remaining-1 at enough
      rw [if_neg (by omega)] at result
      obtain ⟨writes, status, state⟩ := result
      have fee : bodyCost (Batch.unitCost work) n = bodyCost work (1+n) := bodyCost.add work 1 n
      rw [fee] at state
      simp only [dispatchState, Nat.sub_sub, Nat.add_zero]
      exact .done (paid.resumeFlag (cost := 1+n) ctrl code.driver (by omega) writes status state)
    rename_i short
    change ¬ n ≤ st.remaining-1 at short
    rw [if_pos (by omega)] at result
    exact Link.ThroughMemory.done (paid.before.reject
      ⟨m, result.1.trans paid.writes.control.range, result.2⟩)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
