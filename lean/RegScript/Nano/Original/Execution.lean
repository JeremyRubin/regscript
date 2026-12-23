import RegScript.Nano.Mounted.Verification
import RegScript.Nano.Original.Debit
import RegScript.Nano.Raw.Verifier

namespace RegScript.NanoBase.MountedTrace
open PresentedExecution MountedSeed PresentedScan OperandFrame ReleaseControl TapeWalk

/-- Obtain the physical frame and the release entry budget from the
same original witness. Only the mounted opcode and cryptographic state
contracts are supplied by the caller. -/
theorem originalFunded (script stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) (extra : Nat)
    (s : PresentedFrame.Shape) (shapeEq : s=PresentedFrame.shape script stream item control annex)
    (f : Frame (M s extra)) (arms : Handlers (M s extra)) (host : ReleaseMachine.Host)
    (v : Funded) (found : fundedInput script stream item control annex ticks=some v)
    (scanInput : cast (congrArg (fun p => Frame (PresentedScan.size p)) shapeEq) ((scan s extra).get f)=
      PresentedScan.input script stream item control annex ticks)
    (empty : ∀ id j, let cell := ((StoreFrame.store 64 RawSpend.cells).bank id).slots j
      (store s extra).get f (cell.pin OperandFrame.live)=false)
    (context : Frame extra → CSource.Sighash.Cache → VM.Domain → Prop)
    (init : ∀ g, MountedExecution.enter s extra f=some g → context ((PresentedExecution.extension s RawSpend.cells extra).get g)
      (initial v.layout.2.1 stream v.paid).cache (initial v.layout.2.1 stream v.paid).curve)
    (ops : let d := v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin)
      let e := MountedRelease.effects {host with program := v.layout.1.program} d
      let a := PresentedWalk.arms s 64 RawSpend.cells (workspace extra) (by decide) (handlers s RawSpend.cells extra arms)
      ∀ (ad : Frame (PresentedAdmission.size s)) (same : stream.length=s.stream) defs,
        PresentedFrame.observe s ((PresentedAdmission.authenticated s).get ad)=some v.layout.1 →
        DirectoryMachine.Reports (v.layout.1.program.map UInt8.toFin) v.layout.2.1.header (MountedScan.registers s ad) v.layout.2 →
        d.routines.mapM (ReleaseControl.routine d)=some defs → ProgramFrame.accepted (ReleaseControl.scan d false d.main)=some false →
        Operations (⟨ad,d,stream,same,context,none⟩ : Input s extra) a false v.layout.2.1.main.start
          (TapeWalk.invoke (ports s extra) a) (TapeInvocation.relative v.layout.2.1.main.start e) (ReleaseControl.invoke e defs)) :
    ∃ pre, PooledEntry.atEntry v.layout.1.program.length ticks=some pre ∧
      ∃ (i : Input s extra), i.directory=v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin) ∧
        EntryProgram.unpack (CandidateProbe.bits ((PresentedAdmission.receipt s).get i.admission))=some v.paid ∧
        Option.Rel (holds i [] []) (run (PresentedExecution.execute s RawSpend.cells extra arms) f)
          (ReleaseInterpreter.run host v.layout.1.program stream pre.remaining.toNat) := by
  subst s
  let s := PresentedFrame.shape script stream item control annex
  have checked := prepared_input script stream item control annex ticks
  change (scan s extra).get f=PresentedScan.input script stream item control annex ticks at scanInput
  rw [←scanInput,found] at checked
  obtain ⟨pre,entry,enough,budget,_⟩ := (PresentedAdmission.fundedEntry script stream item control annex ticks v found).2
  have localFrame {α β : Type} {P : α → β → Prop} {x : Option α} {v : β} (h : Option.Rel P x (some v)) :
      ∃ y, x=some y ∧ P y v := by cases h with | some eq => exact ⟨_,rfl,eq⟩
  obtain ⟨g,ran,rep⟩ := localFrame checked
  let i : Input s extra := ⟨(retained s).get g,v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin),stream,rfl,context,none⟩
  refine ⟨pre,entry,i,rfl,rep.1,?_⟩
  exact funded s extra arms f i.admission v.layout.1.program stream rfl v.layout.2.1 v.layout.2.2 v.paid g host
    pre.remaining.toNat context ran rfl (parseFunded script stream item control annex ticks v found) rep.2.2
    rep.1 enough budget empty init (fun defs => ops i.admission rfl defs rep.2.1 rep.2.2)

end RegScript.NanoBase.MountedTrace
