import WalkExecAllShaOutput
import WalkExecAllShaSegments
import WalkExecAllServiceInitial
import ExecStreamDigest
import ExecStreamResult

/-! The implicit finalize route hashes each resolved span through the
  installed digest service. Only the output buffer and expansion table
  change, preserving the four-byte header and caller spills. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 260000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word txget : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {svc : Link.Services} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b field sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {w t u v : Registers} {a m z : RAM} {s : Cpu} {st : State}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha

variable {f : Fields} {raw : Bytes} {parts : List Bytes} {ptr sha : Nat}

theorem BaseHandler.streamDigest
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : Stream.DigestCode (loadLinked e.text 0) ext)
    (installed : InstalledServices e svc) (good : svc.context.sha256 = Hash.sha256)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : t 10 = e.v 10)
    (current : StreamCharged e t u m f ptr raw parts)
    (hit : Link.AtPC e.text e.domain s fuel (ext+439) u m)
    (table : StreamTable e t m parts) (direct : flag f = 160)
    (rawIV : raw = encode initial)
    (bounded : parts.all (fun x => x.length ≤ 520) = true) :
    ∃ out, Sha.result raw parts (streamFinal f) f.framed = some out ∧
      Link.ThroughServices e.text e.domain svc (fun back => ∃ v z n,
        WriteState e lengths storage k pos rest st z work calls cursor ∧
        WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner ∧
        StreamOutput e t v z f raw parts out ∧
        Link.AtPC e.text e.domain back n (ext+503) v z) s := by
  have final : streamFinal f = true := by
    cases mode : streamFinal f with
    | true => rfl
    | false =>
      have signed := current.update.mpr mode
      rw [current.signed,direct] at signed
      exact absurd signed (by decide)
  refine ⟨Hash.sha256 (if f.framed then frameParts parts else parts).flatten,?_,?_⟩
  · rw [final,rawIV]; exact Sha.result_initial parts f.framed table.bound bounded
  have sp := current.frame.sp
  have := current.frame.stack.top
  have := current.frame.stack.fits 2
  have := caller.inner.top.trans caller.args.sp
  have mac := current.machine.trans machine
  let addr := readLE e.initial 8 (e.v 10+8)
  have slots := installed.table.current ready.kept
  have field : readLE m 8 (u 8+8) = addr := by
    rw [mac]
    exact read_same _ _ fun i lo hi => ready.metadata.pointer i (.inl ⟨lo,hi⟩)
  have clear : addr+72 ≤ u 2 ∨ u 2+3800 ≤ addr := by
    have := (slots.safe addr (by omega)).1.stack
    have := (slots.safe (addr+71) (by omega)).1.stack
    omega
  have data : SegmentOp.Descriptors e.domain m (u 2+192) parts
      (fun p len => p+len ≤ u 2 ∨ u 2+3800 ≤ p) := by
    rw [sp]
    intro j bs found
    obtain ⟨p,start,len,value,small,valid⟩ := table.table j bs found
    have := valid.1
    exact ⟨p,start,len,value,small,by omega⟩
  have regs := handler.ctrl.entry
  have mapped : Mapped e.domain 352 (u 8) := by rw [mac,regs.machine]; exact regs.mapped
  have room : u 8+352 ≤ 2^64 := by rw [mac,regs.machine]; exact regs.room
  have run := code.run handler.move.image hit
    (fun i lo hi => current.frame.stack.mapped i (by omega) (by omega))
    (by omega) current.count table.bound current.headers current.framing data mapped room
    field slots.cryptoSlots slots.cryptoRoom slots.user slots.digest clear good
  refine run.map ?_
  rintro back ⟨v,z,n,done,held,width,value,same⟩
  have saved : Preserved (put u 1 (v 1)) v := by
    intro i quiet
    by_cases one : i = 1
    · subst i; rfl
    exact (held i one quiet).trans (if_neg one).symm
  have live : ExtensionOp.Frame e.domain t v (e.start+144) z :=
    (current.frame.put 1 (v 1) (by decide)).keep saved (fun i lo hi =>
      same i (by omega) (by omega))
  have future := ready.scratch regs handler.space handler.arena handler.origin
    (z := z) (fun i away => same i (by omega) (by omega))
  rw [sp] at value
  refine ⟨v,z,n,future,caller.keep (fun i area => same i (by omega) (by omega)),?_,done⟩
  refine ⟨live,(held 8 (by decide) rfl).trans current.machine,(held 9 (by decide) rfl).trans current.dst,
    (held 23 (by decide) rfl).trans current.blocks,?_,?_,width.trans (Hash.sha256_length _).symm,value⟩
  · rw [held 22 (by decide) rfl]
    exact current.update
  exact (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans current.fields.output

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
