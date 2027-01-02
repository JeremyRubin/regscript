import WalkExecAllShaFinish
import WalkExecAllExtensionCases

/-! The active stream instruction includes every selector, framing and saved-state encoding. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge
variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a z m : RAM} {lengths storage slots pos cursor ext : Nat}
  {b : UInt8} {work : Work} {calls : UInt32} {args rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}
  {defs : List Routine}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha
variable {f : Fields} {tags : Bytes} {v : Registers}
variable {text : List Nat} {source segments : Nat}
variable {parts : List Bytes} {raw : Bytes} {svc : Link.Services}
variable {sha update : Nat}

theorem BaseHandler.stream {host : ReleaseMachine.Host}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : StreamCode (loadLinked e.text 0) ext sites.byte sites.source segments sha update writer)
    (write : StepWriter e lengths storage writer)
    (bytes : e.bytes = rodata) (below : 0x1cbb0 ≤ e.v 2-execStackDepth)
    (external : readLE e.initial 8 e.workspace = 0)
    (good : svc.context.sha256 = Hash.sha256) :
    StreamBody svc e lengths storage host defs ext := by
  intro k pos b args rest st s a m work calls cursor w t u family fields installed entry
  obtain ⟨f, header, tags, rfl, encoding, read, count⟩ := streamFields fields
  rw [streamModel svc.txContext host k.ids pos b header tags st f family encoding read count
    entry.ready.cells.clean, List.length_append, ← Nat.add_assoc]
  rw [List.append_assoc] at entry
  obtain ⟨z,v,n,ready,caller,frame,size,hit⟩ := handler.streamHeader code.header encoding entry
  have selected := handler.streamResolve code.state code.layout code.back bytes below encoding
    ready caller entry.machine frame size hit
  unfold streamResult
  cases source : streamSource st k.ids.head? f with
  | none =>
    rw [source] at selected
    exact ServiceRun.reject selected
  | some raw =>
    rw [source] at selected
    obtain ⟨h,r,_,p,current,saved,live,len,span,step⟩ := selected
    have iv (direct : flag f = 160) : raw = encode initial := by
      have state := streamStateMask encoding
      rw [direct] at state
      have eq : f.state = 32 := UInt8.toNat_inj.mp state.symm
      rw [streamSource, if_pos eq] at source
      exact (Option.some.inj source).symm
    have run := handler.streamRead code.state code.layout code.list external encoding count
      current saved entry.machine entry.reader live len span step
    simp only [bind, Option.bind_some]
    cases decode : SegmentOp.decode k.ids.head? tags st with
    | none =>
      rw [decode] at run
      exact ServiceRun.reject run
    | some pair =>
      obtain ⟨parts, after⟩ := pair
      rw [decode] at run
      obtain ⟨mem,q,_,work',state,outer,active,input,table,done⟩ := run
      have bounded : parts.all (fun x => x.length ≤ 520) = true := by
        rw [List.all_eq_true]
        intro x member
        obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp member
        obtain ⟨_, _, _, _, small, _⟩ := table.table i x found
        exact decide_eq_true small
      obtain ⟨_, _, next, more⟩ := streamSum code.charge handler.move.image done active input table
      have result := handler.streamCharge code.charge code.finish code.layout external state outer
        entry.machine next more encoding table.bound (descriptorLength table.table)
      simp only [Option.bind_some, guard, bounded, ↓reduceIte, pure, failure]
      split at result
      · rename_i paid
        rw [if_pos paid]
        obtain ⟨_, _, charged, cont⟩ := result
        have top := active.stack.top
        obtain ⟨paidState, paidCaller⟩ := handler.extensionCharged (h := receipt t mem
          (bodyCost work' (streamCost f raw parts))) state outer entry.machine paid top
          (fun _ _ => rfl)
        have := handler.ctrl.entry.top
        have := handler.ctrl.entry.high
        have := handler.ctrl.entry.machine
        have := entry.machine
        have := outer.inner.top.trans outer.args.sp
        exact handler.streamFinish (st := after) code write bytes below installed good encoding iv
          bounded paidState paidCaller entry.machine entry.dst charged
          (table.charged entry.machine (by omega) top) cont
      rename_i insufficient
      rw [if_neg insufficient]
      exact ServiceRun.reject result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
