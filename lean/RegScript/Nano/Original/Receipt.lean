import RegScript.Nano.Transaction.Context
import RegScript.Nano.Original.Context
import RegScript.Nano.Admission.FundedSource

namespace RegScript.NanoBase.RawSpend
open PresentedScan MountedTrace PooledEntry

private abbrev work := WalkTransaction.width+WalkCurve.width

/-- The remaining dispatch obligation is for the actual installed
instructions and authenticated directory on the chosen transaction. -/
def InstructionAgreement (tx : Host.Tx) (idx : UInt32) (input : Host.Input) (s : PresentedFrame.Shape)
    (stream : Bytes) (v : Funded) : Prop :=
  let t := TransactionFields.shape tx
  let ext := storage t work
  let d := v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin)
  let e := MountedRelease.effects (hostFor tx idx input v.layout.1) d
  let arms := PresentedWalk.arms s 64 cells (PresentedExecution.workspace ext) (by decide)
    (PresentedExecution.handlers s cells ext (handlers t s))
  ∀ (ad : Frame (PresentedAdmission.size s)) (same : stream.length=s.stream) defs,
    PresentedFrame.observe s ((PresentedAdmission.authenticated s).get ad)=some v.layout.1 →
    DirectoryMachine.Reports (v.layout.1.program.map UInt8.toFin) v.layout.2.1.header (MountedScan.registers s ad) v.layout.2 →
    d.routines.mapM (ReleaseControl.routine d)=some defs → ProgramFrame.accepted (ReleaseControl.scan d false d.main)=some false →
    Operations (⟨ad,d,stream,same,Context tx idx,none⟩ : MountedTrace.Input s ext) arms false v.layout.2.1.main.start
      (TapeWalk.invoke (MountedTrace.ports s ext) arms) (TapeInvocation.relative v.layout.2.1.main.start e) (ReleaseControl.invoke e defs)

/-- Compare every output of the closed scalar program with release
execution, using the original transaction, witness and pooled balance.
The source receipt starts with both the entry and directory debits. -/
theorem funded_receipt (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes)
    (ticks : UInt32) (i : Host.Input) (selected : tx.inputs[idx.toNat]?=some i) (width : i.spent.script.length=34)
    (v : Funded) (found : fundedInput i.spent.script stream item control annex ticks=some v)
    (atoms : InstructionAgreement tx idx i (PresentedFrame.forWidth 34 stream item control annex) stream v) :
    let t := TransactionFields.shape tx
    let p := PresentedFrame.forWidth 34 stream item control annex
    ∃ pre, atEntry v.layout.1.program.length ticks=some pre ∧
      FinalReceipt.observe (run (program t p) ((FinalReceipt.input _).put (fun _ => false)
        (input tx idx stream item control annex ticks work)))=
        ((ReleaseInterpreter.run (hostFor tx idx i v.layout.1) v.layout.1.program stream pre.remaining.toNat).map
          (publicResult v.paid)).getD CSource.ReleasePublic.zero := by
  let t := TransactionFields.shape tx
  let p := PresentedFrame.forWidth 34 stream item control annex
  let ext := storage t work
  let slots := TransactionFields.scriptBits i.spent.script 34
  let f := (script t p work).put (input tx idx stream item control annex ticks work) slots
  let g := cryptoFrame t p f
  let eq : p=PresentedFrame.shape i.spent.script stream item control annex :=
    congrArg (fun n => PresentedFrame.forWidth n stream item control annex) width.symm
  obtain ⟨u,initialized,scan,store⟩ := initializeStore t p f
  have same := Option.some.inj (initialized.symm.trans (cryptoFrame_eq t p f))
  subst u
  have originalInput : cast (congrArg (fun shape => Frame (PresentedScan.size shape)) eq) ((MountedSeed.scan p ext).get g)=
      PresentedScan.input i.spent.script stream item control annex ticks := by
    have original := scan.trans (selectedScan tx idx stream item control annex ticks work slots)
    rw [show (MountedSeed.scan p ext).get g=_ from original]
    exact actual i.spent.script stream item control annex 34 width ticks
  have context (u) (entered : MountedExecution.enter p ext g=some u) :=
    (MountedExecution.enter_extension p ext g u entered).trans (extension_input tx idx stream item control annex ticks slots)
  obtain ⟨pre,entry,tr,_,paid,relation⟩ := originalFunded i.spent.script stream item control annex ticks ext p eq g
    (handlers t p) (hostFor tx idx i v.layout.1) v found originalInput
    (fun id j => congrFun (store.trans (selectedStore tx idx stream item control annex ticks work slots)) _)
    (Context tx idx) (fun u entered => (context u entered) ▸ initial_context tx idx) atoms
  refine ⟨pre,entry,?_⟩
  rw [←spend_program]
  unfold spend
  rw [presented_eq]
  simp only [selected,guard,width,if_true,bind,Option.bind_some,cryptoFrame_eq]
  let showFrame := observation (PresentedExecution.receipt p cells ext)
  have publish {left right} (related : Option.Rel (holds tr [] []) left right) :
      (left.bind (fun f => some (showFrame f))).getD CSource.ReleasePublic.zero =
        (right.map (publicResult v.paid)).getD CSource.ReleasePublic.zero := by
    cases related with
    | none => rfl
    | some h => exact MountedTrace.publicReceipt tr _ _ v.paid h.1 paid
  exact publish relation

end RegScript.NanoBase.RawSpend
