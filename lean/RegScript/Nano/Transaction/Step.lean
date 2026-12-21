import RegScript.Nano.Raw.Located
import RegScript.Nano.Raw.Selector
import RegScript.Nano.Raw.Signature
import RegScript.Nano.Admission.InvalidSave
import RegScript.Nano.Transaction.Atoms
import RegScript.Nano.Control.DefinitionLocation
import RegScript.Nano.Admission.FundedSource

set_option maxRecDepth 8192
namespace RegScript.NanoBase.RawSpend
open TransactionFields MountedTrace PresentedScan TapeWalk ControlBranch OperandFrame ReleaseControl WalkTransaction

/-- Discharge a parsed transaction-aware atom against the original
transaction, witness commitment and authenticated directory in either
main or an admitted routine. -/
theorem transactionStep (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (input : Host.Input)
    (active : tx.inputs[idx.toNat]?=some input) (e : ReleaseHost.Envelope)
    (i : MountedTrace.Input s (TransactionArm.extra (shape tx))) (ctx : i.context=Context tx idx)
    (authenticated : PresentedFrame.observe s ((PresentedAdmission.authenticated s).get i.admission)=some e)
    (p : DirectorySpans.Plan) (cost : Nat) (directory : i.directory=p.materialize (e.program.map UInt8.toFin))
    (report : DirectoryMachine.Reports (e.program.map UInt8.toFin) p.header (MountedScan.registers s i.admission) (p,cost))
    (parsed : DirectoryPosition.parse (e.program.map UInt8.toFin)=some (p,cost))
    (defs : Bool) (base : Nat) (main : defs=false → base=p.main.start)
    (call : Call (TransactionArm.M (shape tx) s)) (invoke : Invoke ReleaseMachine.State)
    (refs os) (f : Frame (TransactionArm.M (shape tx) s)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (pc len count depth : Nat) (op : Atom) (origin : base≤pc)
    (order : defs=false → TapeRefinement.Ordered (ports s (TransactionArm.extra (shape tx))) refs)
    (target : AtomPath.Located i.directory defs base os pc op)
    (pos : TapeRefinement.Positioned (ports s (TransactionArm.extra (shape tx))) base pc len os f)
    (token : reader i pc len refs.length=.atom count op) (covered : TransactionAtom op) :
    let sh := shape tx
    let extra := TransactionArm.extra sh
    let span := TransactionArm.span sh
    let arms := PresentedWalk.arms s 64 cells span (by decide) (PresentedExecution.handlers s cells extra (handlers sh s))
    (∀ slot,i.borrowed=some slot → before slot (PresentedWalk.extension s 64 cells span) ∧
      before slot (PresentedWalk.store s 64 cells span) ∧ before slot (PresentedWalk.meter s 64 cells span)) →
    Option.Rel (holds i refs os) (eval (atom (ports s extra) arms defs call pc count refs depth) f)
      (runAtom (TapeInvocation.relative base (MountedRelease.effects (hostFor tx idx input e) i.directory)) invoke os depth pc st op) := by
  dsimp only;intro borrow
  let d := i.directory
  let body := match scan d false d.main with | .code xs => xs | _ => []
  let host := {hostFor tx idx input e with mainSize:=d.main.length,siteAt:=fun os pc => (VM.ExecFrame.mk (layoutCode body) d.main.length os).siteAt pc}
  have version : (host.context.version%(2^32)).toNat=tx.version.toNat := by
    change ((tx.version.toNat : Int)%(2^32)).toNat=tx.version.toNat
    have := tx.version.toNat_lt;omega
  have visit (dst : Option (Fin 15)) (h : UInt8) (family : h.toNat/16=11)
      (member : AtomPath.Located i.directory defs base os pc (.ordinary h (locatedArgs dst)))
      (read_ : reader i pc len refs.length=.atom count (.ordinary h (locatedArgs dst))) :
      Option.Rel (holds i refs os) (eval (atom (ports s _) (PresentedWalk.arms s 64 cells _ (by decide)
        (PresentedExecution.handlers s cells _ (handlers (shape tx) s))) defs call pc count refs depth) f)
        (ReleaseMachine.ordinary host os (pc-base) h (locatedArgs dst) st) := by
    cases defs with
    | true =>
      cases dst with
      | none => exact False.elim (AtomPath.definitionSite member family rfl)
      | some x => exact False.elim (AtomPath.definitionSite member family rfl)
    | false =>
      have win : WalkSite.MainWindow s i.admission i.directory base := by
        rw [main rfl,directory];exact WalkSite.mainWindow s i.admission _ p cost report parsed
      have bound := WalkSite.window_bound win.bytes
      have whole : (MountedScan.registers s i.admission).bytes.toList.length=PresentedScan.cap s := Vector.length_toList
      rw [whole] at bound
      have cap : PresentedScan.cap s≤4000000 := Nat.min_le_left ..
      apply locatedAtom s tx idx i ctx refs os f st old base pc len count depth dst h family call read_ host rfl _ win
        (by omega) origin (order rfl) member borrow
      obtain ⟨xs,decl,_⟩ := member
      have equal : body=xs := by simp only [body,d,decl]
      change (VM.ExecFrame.mk (layoutCode body) d.main.length os).siteAt (pc-base)=_
      rw [equal];exact (ReleaseSite.siteAt_eq i.directory xs decl os (pc-base)).symm
  cases covered with
  | sighash h flag family =>
    exact signatureAtom s tx idx input active i ctx e authenticated refs os f st old base pc len count depth flag h family defs call token host
      (fun _ _ => rfl) borrow
  | lock h sel mode family =>
    exact selectorAtom s tx idx input active i ctx refs os f st old base pc len count depth (some mode) sel h family
      (by intro bad;contradiction) defs call token pos host version rfl rfl borrow
  | selectSite h sel family small =>
    exact selectorAtom s tx idx input active i ctx refs os f st old base pc len count depth none sel h family
      (fun _ => small) defs call token pos host version rfl rfl borrow
  | here h family => exact visit none h family target token
  | save h dst family =>
    by_cases valid : dst.toNat<15
    · let reg : Fin 15 := ⟨dst.toNat,valid⟩
      have bytes : locatedArgs (some reg)=[0x1b,0xfe,dst] := by simp [locatedArgs,reg]
      rw [←bytes] at token target ⊢
      exact visit (some reg) h family target token
    · exact invalidSaveAtom s (shape tx) i refs os f st old base pc len count depth h dst family (by omega) defs call token host

end RegScript.NanoBase.RawSpend
