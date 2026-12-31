import WalkExecAllShaSum
import WalkExecAllShaResume
import WalkExecAllShaCharge
import WalkExecAllShaDigest
import WalkExecAllShaWrite
import WalkExecAllJoin

/-! Connect the charged descriptor table to the selected hash implementation and the final writer. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge
variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {z m : RAM} {lengths storage slots pos cursor fuel ext pc : Nat}
  {b : UInt8} {work : Work} {calls : UInt32} {args rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha
variable {f : Fields} {v : Registers}
variable {domain : Nat → Prop} {text : List Nat} {source segments ptr : Nat}
variable {parts : List Bytes} {raw : Bytes} {svc : Link.Services}
variable {sha update : Nat} {out : Bytes}

structure StreamCode (code : List Insn) (ext byte source segments sha update writer : Nat) : Prop where
  layout : ExtensionOp.Layout code ext
  header : Extended.Stream code ext byte
  state : Stream.SourceCode code ext source segments
  list : SegmentOp.StreamCode code segments source
  charge : Stream.ChargeCode code ext
  digest : Stream.DigestCode code ext
  finish : Stream.FinishCode code ext sha writer
  resume : Sha.Resume.Code code sha update
  compress : Sha.Update.Code code update
  back : address (ext+227) < 2^64

theorem StreamTable.charged {cost : Nat} (table : StreamTable e t m parts)
    (machine : t 10 = e.v 10) (above : t 2 ≤ t 10)
    (top : ExtensionOp.base t+3904 = t 2) :
    StreamTable e t (receipt t m (bodyCost work cost)) parts := by
  have := table.bound
  refine ⟨table.bound, (read_same _ _ (fun i lo hi =>
    receipt_outside _ _ _ _ (by omega))).trans table.count, table.table.keep ?_ ?_⟩
  · exact fun i lo hi => receipt_outside _ _ _ _ (by omega)
  intro p len valid i lo hi
  have := valid.2
  unfold SourceOp.MeterClear at this
  exact receipt_outside _ _ _ _ (by omega)

theorem BaseHandler.streamFinish
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : StreamCode (loadLinked e.text 0) ext sites.byte sites.source segments sha update writer)
    (write : StepWriter e lengths storage writer)
    (bytes : e.bytes = rodata) (below : 0x1bbe0 ≤ e.v 2-execStackDepth)
    (installed : InstalledServices e svc) (good : svc.context.sha256 = Hash.sha256)
    (encoding : Encoding args f) (iv : flag f = 160 → raw = encode initial)
    (bounded : parts.all (fun x => x.length ≤ 520) = true)
    (ready : WriteState e lengths storage k pos rest
  {st with remaining := st.remaining - streamCost f raw parts} m
      (bodyCost work (streamCost f raw parts)) calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : t 10 = e.v 10) (dst : t 13 = b.toNat%16)
    (live : StreamCharged e t u m f ptr raw parts)
    (table : StreamTable e t m parts)
    (hit : Link.AtPC e.text e.domain s fuel (if flag f = 160 then ext+423 else ext+467) u m) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      ((Sha.result raw parts (streamFinal f) f.framed).bind fun out =>
        writeValue (streamCharged f raw parts st) b (streamOutput f out))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  by_cases direct : flag f = 160
  · rw [if_pos direct] at hit
    obtain ⟨out, ok, hash⟩ := handler.streamDigest code.digest installed good ready caller
      machine live hit table direct (iv direct) bounded
    rw [ok, Option.bind_some]
    refine Link.ThroughServices.bind hash ?_
    rintro back ⟨v,z,n,after,saved,current,exit⟩
    exact handler.streamWrite (st := st) (effects := effects) (defs := defs) code.finish code.layout
      write after saved machine dst current exit encoding ok
  rw [if_neg direct] at hit
  have hash := handler.streamResume code.finish code.layout code.resume code.compress
    bytes below ready caller live table hit
  cases ok : Sha.result raw parts (streamFinal f) f.framed with
  | none =>
    rw [ok] at hash
    exact Run.services hash
  | some out =>
    rw [ok] at hash
    rw [Option.bind_some]
    refine Link.ThroughServices.bind (Link.ThroughMemory.services hash) ?_
    rintro back ⟨v,z,n,after,saved,current,exit⟩
    exact handler.streamWrite (st := st) (effects := effects) (defs := defs) code.finish code.layout
      write after saved machine dst current exit encoding ok

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
