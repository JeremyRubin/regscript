import RegScript.Nano.Signature.Witness
import RegScript.Nano.Mounted.Signature
import RegScript.Nano.Signature.Completion
import RegScript.Nano.Transaction.Route

set_option maxRecDepth 8192
namespace RegScript.NanoBase.RawSpend
open TransactionFields MountedTrace WalkTransaction OperandFrame CandidateProbe ReleaseMachine TapeWalk ControlBranch

private def castBytes {a b : Option Nat} (eq : a=b) (p : Fin (b.getD 0) → BytePins m) : Fin (a.getD 0) → BytePins m :=
  fun i => p (Fin.cast (congrArg (fun o => o.getD 0) eq) i)

private theorem castRows {a b : Option Nat} (eq : a=b) (p : Fin (b.getD 0) → BytePins m) : List.ofFn (castBytes eq p)=List.ofFn p := by
  subst a;rfl

private theorem layout {a b : Option Nat} (eq : a=b) (p : WalkPayload.Ports n m bs cs) (work : Layout width m)
    {sh : Shape} (raw : Layout (total sh*8) m) (leaf : Fin 32 → BytePins m) (ann : Fin (b.getD 0) → BytePins m)
    (short : 8≤bs) (len : Fin 32 → Fin m) (here : Nat → Layout 32 m → Plan m) (next : UInt8 → Nat → Nat → Plan m)
    (h : UInt8) (pc count : Nat) :
    WalkTransaction.plan (ann:=a) p work raw leaf (castBytes eq ann) short len here next h pc count=
      WalkTransaction.plan (ann:=b) p work raw leaf ann short len here next h pc count := by subst a;rfl

private theorem lifted (source : Layout k m) (view : Fin n → BytePins k) (f : Frame m) :
    (List.ofFn (fun i j => source.pin (view i j))).map (octet f)=(List.ofFn view).map (octet (source.get f)) := by
  simp only [List.map_ofFn];rfl

/-- Raw SIGHASH uses the retained witness leaf and annex, selected
transaction input and on-frame seven-slot cache. Register and bank-zero
destinations both advance the complete trace, including cache hits. -/
theorem signatureAtom (s : PresentedFrame.Shape) (tx : RegScript.Host.Tx) (idx : UInt32)
    (input : RegScript.Host.Input) (active : tx.inputs[idx.toNat]?=some input)
    (i : Input s (TransactionArm.extra (shape tx))) (ctx : i.context=Context tx idx)
    (e : ReleaseHost.Envelope) (envelope : PresentedFrame.observe s ((PresentedAdmission.authenticated s).get i.admission)=some e)
    (refs os) (f : Frame (TransactionArm.M (shape tx) s)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (base pc len count depth : Nat) (flag h : UInt8) (family : h.toNat/16=13) (defs : Bool) (call : Call (TransactionArm.M (shape tx) s))
    (token : reader i pc len refs.length=.atom count (.ordinary h [flag])) (host : ReleaseMachine.Host)
    (real : ∀ site flag,host.context.sighash site flag=RegScript.Host.sighash Hash.sha256 tx idx e.leaf e.annex site flag) :
    let sh := shape tx
    let extra := TransactionArm.extra sh
    let span := TransactionArm.span sh
    let arm := PresentedWalk.arms s 64 cells span (by decide) (PresentedExecution.handlers s cells extra (handlers sh s))
    (∀ slot,i.borrowed=some slot → before slot (PresentedWalk.extension s 64 cells span) ∧
      before slot (PresentedWalk.store s 64 cells span) ∧ before slot (PresentedWalk.meter s 64 cells span)) →
    Option.Rel (holds i refs os) (eval (atom (ports s extra) arm defs call pc count refs depth) f)
      (ReleaseMachine.ordinary host os (pc-base) h [flag] st) := by
  dsimp only;intro borrowed
  let sh := shape tx
  let extra := TransactionArm.extra sh
  let span := TransactionArm.span sh
  let p := TransactionArm.ports sh s
  let ext := TransactionArm.mounted sh s
  let w := ext.inside (TransactionArm.cache sh)
  let raw := ext.inside (TransactionArm.raw sh)
  let init := {st with code:=[flag]}
  obtain ⟨width_,pins⟩ := ordinaryPins i refs os f st old token
  have hd : octet f ((ports s extra).bytes pc)=h := pins 0 (by simp)
  have flag_ : octet (p.source.get f) (p.code (pc+1))=flag := (TransactionArm.scanByte s cells extra (pc+1) f).trans (pins 1 (by simp))
  obtain ⟨_,_,records⟩ := old.1.record
  obtain ⟨leaf,shape_,annex⟩ := TransactionArm.witnessHash s i.admission (p.source.get f) e records.2 envelope
  let ann := castBytes shape_ (TransactionArm.annexSlice s)
  let lv := TransactionArm.leafSlice s
  have context : Context tx idx ((PresentedExecution.extension s cells extra).get f) st.cache st.curve := ctx ▸ old.1.context
  have room : idx.toNat<sh.inputs.length := by
    have inside := (List.getElem?_eq_some_iff.mp active).1
    simpa [sh,shape] using inside
  have preparation : Ready p tx idx e.leaf e.annex raw (fun i j => p.source.pin (lv i j))
      (fun i j => p.source.pin (ann i j)) w f init := by
    refine ⟨TransactionArm.rawInput s tx idx f _ _ context,?_,?_,ArithmeticCall.preservedStore old.1.values init rfl rfl,
      (TransactionArm.selectedCache s tx idx f _ _ context).symm⟩
    · rw [lifted];exact leaf
    · rw [lifted,show List.ofFn ann=List.ofFn (TransactionArm.annexSlice s) from castRows shape_ _];exact annex
  have first := mounted_signature s cells extra tx idx room e.leaf e.annex (TransactionArm.raw sh) (TransactionArm.cache sh)
    (TransactionArm.separate sh) lv ann (TransactionArm.word sh s DirectoryMachine.mainSize) (TransactionArm.here sh s)
    (TransactionArm.next sh s) h family pc f host os.head? init flag [] rfl real old.1.room old.1.counters flag_ preparation
  rw [correct] at first
  rw [signatureRoute s sh defs call pc count refs depth f h family hd,show count=2 from width_,TransactionArm.selected]
  rw [←layout shape_]
  apply framedSignature host os (pc-base) h flag st family first
  intro g v ran facts
  obtain ⟨empty,valid,fit,stream,curve⟩ := signatureResult tx idx e.leaf e.annex host real os.head? (h.toNat%16) flag st v
    64 cells old.1.fits old.1.room ran
  obtain ⟨store,chosen,meter,bill,paid,keep⟩ := facts
  have cache : cacheAt ((PresentedExecution.extension s cells extra).inside (cacheRegion sh)) g=v.2.cache := by
    rw [TransactionArm.association];exact chosen.symm
  refine ⟨empty,transactionEffect s tx idx refs os f g st v.2 i ctx old valid fit stream curve store meter cache ⟨bill,paid,?_⟩ borrowed⟩
  intro j off away
  rw [TransactionArm.association] at off
  apply keep j off
  exact StoreFrame.stable_outside (StoreFrame.store 64 cells) p.store (by decide) (valueRow w) (fun _ => (valueRow w).pin live) j away

end RegScript.NanoBase.RawSpend
