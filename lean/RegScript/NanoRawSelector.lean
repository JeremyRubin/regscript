import RegScript.NanoTransactionRoute
import RegScript.NanoTransactionInstallation
import RegScript.NanoTransactionSelector

set_option maxRecDepth 8192
namespace RegScript.NanoBase.RawSpend
open TransactionFields MountedTrace WalkTransaction OperandFrame CandidateProbe ReleaseMachine TapeWalk ControlBranch VM

private theorem strengthen {r p : α → β → Prop} {x : Option α} {y : Option β} (h : Option.Rel r x y)
    (step : ∀ g v,y=some v → r g v → p g v) : Option.Rel p x y := by
  cases h with | none => exact .none | some v => exact .some (step _ _ rfl v)

private theorem scanByte (s : PresentedFrame.Shape) (cs extra pc : Nat)
    (f : Frame (PresentedExecution.Machine s cs extra)) :
    let p := PresentedExecution.ports s cs extra
    octet (p.source.get f) (p.code pc)=octet f ((PresentedWalk.pins s 64 cs (PresentedExecution.workspace extra)).bytes pc) := rfl

/-- Execute the four timelocks or an explicit signature-site selector
from the raw policy dispatcher, with the complete source state after
operand acquisition and the transaction-specific predicate. -/
theorem selectorAtom (s : PresentedFrame.Shape) (tx : RegScript.Host.Tx) (idx : UInt32)
    (input : RegScript.Host.Input) (active : tx.inputs[idx.toNat]?=some input)
    (i : Input s (TransactionArm.extra (shape tx))) (ctx : i.context=Context tx idx)
    (refs os) (f : Frame (TransactionArm.M (shape tx) s)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (base pc len count depth : Nat) (mode : Option CTimelock.Mode) (sel h : UInt8) (family : h.toNat/16=11)
    (small : mode=none → sel.toNat<254) (defs : Bool) (call : Call (TransactionArm.M (shape tx) s))
    (token : reader i pc len refs.length=.atom count (.ordinary h [selectorKind mode,sel]))
    (pos : TapeRefinement.Positioned (ports s (TransactionArm.extra (shape tx))) base pc len os f)
    (host : ReleaseMachine.Host) (version : (host.context.version%(2^32)).toNat=tx.version.toNat)
    (time : host.context.lockTime=tx.lockTime) (seq_ : host.context.sequence=input.sequence) :
    let sh := shape tx
    let extra := TransactionArm.extra sh
    let span := TransactionArm.span sh
    let arm := PresentedWalk.arms s 64 cells span (by decide) (PresentedExecution.handlers s cells extra (handlers sh s))
    (∀ slot,i.borrowed=some slot → before slot (PresentedWalk.extension s 64 cells span) ∧
      before slot (PresentedWalk.store s 64 cells span) ∧ before slot (PresentedWalk.meter s 64 cells span)) →
    Option.Rel (holds i refs os) (eval (atom (ports s extra) arm defs call pc count refs depth) f)
      (ReleaseMachine.ordinary host os (pc-base) h [selectorKind mode,sel] st) := by
  dsimp only;intro borrowed
  let sh := shape tx
  let extra := TransactionArm.extra sh
  let span := TransactionArm.span sh
  let p := TransactionArm.ports sh s
  let ext := TransactionArm.mounted sh s
  let work := TransactionArm.cache sh
  let w := ext.inside work
  let raw := TransactionArm.raw sh
  let target := selectorKind mode
  let init := {st with code:=[target,sel]}
  let src := sourcePolicy host os (pc-base) (h.toNat%16) init
  let charge := fun t : ReleaseMachine.State => fun j : Fin 128 => (ExecMeter.encode (ExecMeter.ofState t)).getLsbD j.val
  let lanes := PresentedWalk.counters s 64 cells span
  let step := WalkTransaction.plan (s:=sh) (ann:=s.annex) p w (ext.inside raw) (TransactionArm.leaf sh s) (TransactionArm.annex sh s)
    (by decide) (TransactionArm.word sh s DirectoryMachine.mainSize) (TransactionArm.here sh s) (TransactionArm.next sh s) h pc 3
  obtain ⟨width_,pins⟩ := ordinaryPins i refs os f st old token
  have hd := pins 0 (by simp)
  have op : octet f ((ports s extra).bytes (pc+1))=target := pins 1 (by simp)
  have data : octet f ((ports s extra).bytes (pc+2))=sel := pins 2 (by simp)
  have width_eq : count=3 := width_
  have support : target=0x1b ∨ ∃ m : CTimelock.Mode,target=m.op := by cases mode with | none => exact .inl rfl | some m => exact .inr ⟨m,rfl⟩
  rw [rawPolicyRoute s sh defs call pc count refs depth f h target family support hd op,width_eq,TransactionArm.selected]
  have current := ready i refs os f st old pos
  have values := ArithmeticCall.preservedStore old.1.values init rfl rfl
  have context : Context tx idx ((PresentedExecution.extension s cells extra).get f) st.cache st.curve := ctx ▸ old.1.context
  have cache := TransactionArm.selectedCache s tx idx f _ _ context
  have related : Option.Rel (fun g (v : Unit × ReleaseMachine.State) =>
      StoreHolds (StoreFrame.store 64 cells) (p.store.get g) v.2 ∧ lanes.get g=charge v.2 ∧ cacheAt w g=v.2.cache ∧
      ∃ bill,MeterViews.Stable s 64 cells span f bill ∧ ∀ j,w.localPin j=none → g j=bill j) (run (lower step) f) src := by
    cases mode with
    | none =>
      exact mounted_explicit s cells extra work (t:=sh) (ann:=s.annex) (ext.inside raw) (TransactionArm.leaf sh s) (TransactionArm.annex sh s)
        _ (TransactionArm.here sh s) (TransactionArm.next sh s) h family sel (small rfl) pc f host os (h.toNat%16) (pc-base)
        init [] rfl old.1.room op data values old.1.counters cache current.ordinal
    | some m =>
      have typedOp : octet (p.source.get f) (p.code (pc+1))=m.op := (scanByte s cells extra (pc+1) f).trans op
      have typedData : octet (p.source.get f) (p.code (pc+2))=sel := (scanByte s cells extra (pc+2) f).trans data
      have locked := mounted_lock s cells extra tx idx input active raw work (TransactionArm.separate sh)
        (ann:=s.annex) (TransactionArm.leaf sh s) (TransactionArm.annex sh s) (TransactionArm.word sh s DirectoryMachine.mainSize) (TransactionArm.here sh s) (TransactionArm.next sh s)
        h family m sel pc f host os (h.toNat%16) (pc-base) init [] rfl old.1.room version time seq_
        (TransactionArm.rawInput s tx idx f _ _ context) typedOp typedData values old.1.counters current.ordinal
      apply strengthen locked
      intro g v result facts
      obtain ⟨stored,meter,bill,paid,keep⟩ := facts
      have post := selectorResult st sel (some m) small host os (pc-base) (h.toNat%16) v 64 cells (by decide) _ current old.1.fits old.1.room result
      have same : cacheAt w bill=cacheAt w f := by
        rw [embeddedCache,embeddedCache]
        exact congrArg (cacheAt work) (MeterViews.external paid)
      exact ⟨stored,meter,(rowKeepsCache w bill g keep).trans (same.trans (cache.trans (post.2.2.2.2.2 rfl).symm)),
        bill,paid,fun j off => keep j (off_row w j off)⟩
  rw [correct] at related
  apply framedPolicy host os (pc-base) h [target,sel] st family related
  intro g v ran info
  obtain ⟨empty,room,fit,stream,curve,_⟩ := selectorResult st sel mode small host os (pc-base) (h.toNat%16) v
    64 cells (by decide) _ current old.1.fits old.1.room ran
  obtain ⟨store,meter,chosen,bill,paid,keep⟩ := info
  change cacheAt ((TransactionArm.mounted sh s).inside (TransactionArm.cache sh)) g=v.2.cache at chosen
  rw [←TransactionArm.association] at chosen
  refine ⟨empty,transactionEffect s tx idx refs os f g st v.2 i ctx old room fit stream curve store meter chosen
    ⟨bill,paid,?_⟩ borrowed⟩
  intro j off _
  rw [TransactionArm.association] at off
  exact keep j off

end RegScript.NanoBase.RawSpend
