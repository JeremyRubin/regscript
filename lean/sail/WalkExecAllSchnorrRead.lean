import ExecPolicySchnorrRead
import WalkExecAllBank
import WalkExecAllBaseSource
import WalkExecAllLiteralMemory
import WalkExecAllPairRead
import WalkExecAllWritePrepare

/-! Read three BIP340SCHNORR operands before the first curve load.
  Both forms preserve the walker but resume at different call sites. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w : Registers}
  {a z : RAM} {lengths storage slots pos cursor : Nat} {b l r q : UInt8}
  {work : Work} {calls : UInt32} {rest : Bytes} {site : BatchId.Site} {sites : BaseSites}
  {byte policy slice product bank take reader writer cell : Nat}

private theorem readerChanges {v : Registers} {h m : RAM}
    (original : BeforeArgs v z a) (before : BeforeArgs v h a) (reads : PolicyRead v m h) :
    ReadStep v m a ∧ ReadStep v m z := by
  have same : ReadStep v m a := fun i area pos fee =>
    (reads i (by omega) pos).trans (before i (by omega) pos fee)
  exact ⟨same, fun i area pos fee =>
    (same i area pos fee).trans (original i (by omega) pos fee).symm⟩

structure SchnorrReturn (e : Main) (t : Registers) (ret : Nat) (b : UInt8) (h : RAM) : Prop where
  top : t 2+112 = e.v 2
  machine : t 10 = e.v 10
  dst : t 13 = b.toNat%16
  resume : ∀ {back z ok}, WalkSpills e.v z h → PolicyOp.Answer e.text e.domain back t ret z ok →
    AtStatus e.text e.domain back e.v e.caller e.pc z e.site e.owner (stepStatus ok.toNat)

def SchnorrRead (e : Main) (lengths storage policy : Nat) (k : Scope) (next : Nat)
    (b l r q : UInt8) (rest : Bytes) (st : State) (s : Cpu) (a : RAM)
    (work : Work) (calls : UInt32) (cursor : Nat) :=
    match SourceOp.value st.registers st.banks k.ids.head? l,
        SourceOp.value st.registers st.banks k.ids.head? r,
        SourceOp.value st.registers st.banks k.ids.head? q with
    | some pk, some sig, some msg => ∃ h t m u fuel i j d ret,
      SchnorrReturn e t ret b h ∧
      WalkSpills e.v m h ∧ ReadStep e.v m a ∧
      WriteState e lengths storage k next rest (dispatchState st) m
        (Batch.unitCost work) (calls+1) cursor ∧
      PolicyOp.Active e.domain t u ret m ∧
      PolicyOp.VerifyMachine e.domain t m (Batch.unitCost work) ∧
      PolicyOp.Pair.Span e.domain t m 16 i pk ∧ PolicyOp.Pair.Retained t i pk ∧
      PolicyOp.Pair.Span e.domain t m 576 j sig ∧ PolicyOp.Pair.Retained t j sig ∧
      PolicyOp.Pair.Span e.domain t m 560 d msg ∧ PolicyOp.Pair.Retained t d msg ∧
      Link.AtPC e.text e.domain s fuel (policy+296) u m
    | _, _, _ => e.result none s

theorem BaseHandler.schnorrRead
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (packed : PackedCode e.text e.start byte policy slice product bank)
    (code : PolicyOp.Schnorr.ReadCode e.text e.bytes e.addr policy sites.operand)
    (family : b.toNat/16 = 11) (canonical : overlong 36 (l::r::q::rest) = false)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      ([36,l,r,q] ++ rest) st s a z work calls cursor w) :
    SchnorrRead e lengths storage policy k (pos+1+4) b l r q rest st s a work calls cursor := by
  have target : PackedPolicy.target 36 = 621 := by decide +kernel
  have entry := handler.ctrl.entry
  obtain ⟨h, before, _, _, _, t, caller, call, state, input, hit⟩ :=
    paid.enterPacked (kind := 36) (bs := l::r::q::rest) handler.origin packed entry
      handler.space family target (by decide) (by omega) canonical
  have stack := handler.space.stack entry caller call
  have machine := call.verifyMachine entry caller state.budget
  have sp := call.top.trans caller.args.sp
  have rd := call.reader.trans caller.call.reader
  have ptr := call.machine.trans caller.call.machine
  have ordinal := (before.ordinal entry).trans (paid.before.walk.2.ordinal paid.before.idle)
  have := input.rom
  have := machine.above
  rw [handler.origin] at state code
  have resolve {start offset : Nat} {sel : UInt8} (inside : offset+16 ≤ 592) :
      PolicyOp.Schnorr.Resolve e.text e.domain s t (e.start+688) start sites.source offset h sel
        (SourceOp.value st.registers st.banks k.ids.head? sel) :=
    paid.data.2.resolveSpan handler.ctrl handler.move handler.access handler.space handler.arena
      handler.gap handler.endPtr handler.rom before.control.range ordinal sp rd ptr state inside
  obtain ⟨m, scratch, result⟩ := code.run handler.move.move.reader
    handler.move.move.entry handler.move.image hit stack call.kind machine
    input.header input.above input.below input.wire input.input input.apart state.rom.toRodata
    (by omega)
    (x := SourceOp.value st.registers st.banks k.ids.head? l)
    (y := SourceOp.value st.registers st.banks k.ids.head? r)
    (z := SourceOp.value st.registers st.banks k.ids.head? q)
    (resolve (by decide)) (resolve (by decide)) (resolve (by decide))
  have held := pairScratch sp rd scratch
  obtain ⟨read, step⟩ := readerChanges paid.writes before held
  have reject (failed : PolicyOp.Answer e.text e.domain s t (e.start+688) m false) :
      e.result none s := by
    have ctrl := handler.control
    have status := caller.packedPolicyStatus ctrl.effect held.spills failed
    exact paid.before.reject ⟨_, read.range,
      (status.failed ctrl.finish.status ctrl.finish.image (by decide) (by decide)).free
        ctrl.finish.status ctrl.finish.exit ctrl.finish.image⟩
  unfold SchnorrRead
  cases key : SourceOp.value st.registers st.banks k.ids.head? l <;> rw [key] at result
  · exact reject result
  cases sig : SourceOp.value st.registers st.banks k.ids.head? r <;> rw [sig] at result
  · exact reject result
  cases msg : SourceOp.value st.registers st.banks k.ids.head? q <;> rw [msg] at result
  · exact reject result
  obtain ⟨fuel, u, i, j, d, active, budget, tail, spans⟩ := result
  have resume : SchnorrReturn e t (e.start+688) b h :=
    ⟨sp, ptr, call.dst, fun spills out => caller.packedPolicyStatus handler.control.effect spills out⟩
  refine ⟨h, t, m, u, fuel, i, j, d, _, resume, held.spills, read, ?_, active, budget, spans⟩
  have old := paid.op.state
  rw [Scope.afterByte paid.before.head] at old
  have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by simp [bodyCost]
  have exec := readArgs (args := [36,l,r,q]) (rest := rest) old entry handler.origin
    handler.space step (state.budget.keep (fun i lo _ => held.field entry i lo))
  have position := tail.pos
  rw [rd, show e.v 2+10088+16 = e.v 2+10104 by omega] at position
  have ready := paid.writeState (args := [36,l,r,q]) (rest := rest) entry
    handler.space handler.arena (Nat.zero_le _) read (by
      rw [free]
      apply exec
      rw [position]
      simp only [Scope.reader, List.length_cons, List.length_nil]
      omega)
  rw [free] at ready
  exact ready

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
