import RegScript.Nano.Transaction.Route
import RegScript.Nano.Transaction.Framed

set_option maxRecDepth 8192
namespace RegScript.NanoBase.RawSpend
open TransactionFields MountedTrace WalkTransaction OperandFrame CandidateProbe ReleaseMachine TapeWalk ControlBranch

private abbrev work := WalkTransaction.width+WalkCurve.width

/-- An actual scanner atom in the original-input machine advances the
full interpreter relation across HERE or SAVE, including nested repeats. -/
theorem locatedAtom (s : PresentedFrame.Shape) (tx : RegScript.Host.Tx) (idx : UInt32)
    (i : Input s (storage (shape tx) work)) (ctx : i.context=Context tx idx)
    (refs os) (f : Frame (Machine (shape tx) s work)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (base pc len count depth : Nat) (dst : Option (Fin 15)) (h : UInt8) (family : h.toNat/16=11)
    (call : Call (Machine (shape tx) s work))
    (token : reader i pc len refs.length=.atom count (.ordinary h (locatedArgs dst)))
    (host : ReleaseMachine.Host) (size : host.mainSize=i.directory.main.length)
    (real : host.siteAt os (pc-base)=ReleaseSite.siteAt i.directory os (pc-base))
    (window : WalkSite.MainWindow s i.admission i.directory base) (bound : i.directory.main.length≤4000000)
    (origin : base≤pc) (order : TapeRefinement.Ordered (ports s (storage (shape tx) work)) refs)
    (path : AtomPath.Located i.directory false base os pc (.ordinary h (locatedArgs dst))) :
    let sh := shape tx
    let ext := storage sh work
    let span := PresentedExecution.workspace ext
    let arm := PresentedWalk.arms s 64 cells span (by decide) (PresentedExecution.handlers s cells ext (handlers sh s))
    (∀ slot,i.borrowed=some slot → before slot (PresentedWalk.extension s 64 cells span) ∧
      before slot (PresentedWalk.store s 64 cells span) ∧ before slot (PresentedWalk.meter s 64 cells span)) →
    Option.Rel (holds i refs os) (eval (atom (ports s ext) arm false call pc count refs depth) f)
      (ReleaseMachine.ordinary host os (pc-base) h (locatedArgs dst) st) := by
  dsimp only
  intro borrowed
  let sh := shape tx
  let extra := storage sh work
  let span := PresentedExecution.workspace extra
  let p := PresentedExecution.ports s cells extra
  let tape := ports s extra
  let outer := PresentedWalk.extension s 64 cells span
  let ext := PresentedExecution.extension s cells extra
  let stack := PresentedWalk.store s 64 cells span
  let workPort : Layout width span := (Product.right _ extra).inside (cacheRegion sh)
  let w := outer.inside workPort
  let src := witness sh s work
  let leaf := fun i bit => src.pin (PresentedFrame.leafPin s i bit)
  let annex := fun i bit => src.pin (PresentedFrame.annexPin s i bit)
  let c := ext.inside (curveRegion sh)
  let code_ := fun off bit => p.source.pin (p.code off bit)
  let next := WalkCurve.plan stack c (by decide) p.fee code_ (fun _ _ _ => WalkValue.fail)
  obtain ⟨width_,raw⟩ := ordinaryPins i refs os f st old token
  have hd : octet f (tape.bytes pc)=h := raw 0 (by simp)
  have cmd : octet f (tape.bytes (pc+1))=0x1b := by cases dst <;> exact raw 1 (by simp [locatedArgs])
  have sel : octet f (tape.bytes (pc+2))=(if dst.isSome then 0xfe else 0xff) := by
    cases dst <;> exact raw 2 (by simp [locatedArgs])
  have dest (reg) (where_ : dst=some reg) : octet f (tape.bytes (pc+3))=reg.val.toUInt8 := by
    subst dst;exact raw 3 (by simp [locatedArgs])
  obtain ⟨parsed,valid,here⟩ := path
  obtain ⟨early,status,records⟩ := old.1.record
  rw [valid] at status
  have ordinary : early=false := (Option.some.inj status).symm
  subst early
  let args := locatedArgs dst
  let initial := {st with code:=args}
  have context : Context tx idx (ext.get f) st.cache st.curve := ctx ▸ old.1.context
  have group_ : ext.inside (cacheRegion sh)=w := Layout.inside_assoc _ _ _
  have cache : cacheAt w f=st.cache := group_ ▸ (embeddedCache (cacheRegion sh) ext f).trans context.2.1
  have first := mounted_located s cells extra workPort (t:=sh) (ann:=s.annex) (transaction sh s work) leaf annex next h family dst i.admission
    i.directory base pc origin refs os parsed valid here.focus window bound f host size real (h.toNat%16) initial [] (by simp [initial,args])
    old.1.room records old.2.1 order cmd sel dest (ArithmeticCall.preservedStore old.1.values initial rfl rfl) old.1.counters cache
  rw [rawPolicyRoute s sh false call pc count refs depth f h 0x1b family (.inl rfl) hd cmd,width_]
  rw [correct] at first
  let words := fun r => (PresentedWalk.word s 64 cells span r).pin
  let place := WalkSite.plan tape (words DirectoryMachine.position) (words DirectoryMachine.mainSize)
  have route : (handlers sh s).ordinary h pc (1+args.length)=WalkTransaction.plan (s:=sh) (ann:=s.annex) p w
      (transaction sh s work) leaf annex (by decide) (words DirectoryMachine.mainSize) place next h pc (1+args.length) := by
    let low := Product.left WalkTransaction.width WalkCurve.width
    let high := Product.right WalkTransaction.width WalkCurve.width
    let actual := ext.inside (cryptoRegion sh)
    have castCache : actual.inside low=w := (Layout.inside_assoc _ _ _).trans group_
    have castCurve : actual.inside high=c := Layout.inside_assoc _ _ _
    change WalkTransaction.plan (s:=sh) (ann:=s.annex) p (actual.inside low) (transaction sh s work) leaf annex
      (by decide) (words DirectoryMachine.mainSize) place
      (WalkCurve.plan stack (actual.inside high) (by decide) p.fee code_ (fun _ _ _ => WalkValue.fail)) h pc (1+args.length)=_
    rw [castCache,castCurve]
  rw [route]
  apply framedPolicy host os (pc-base) h args st family first
  intro g v ran info
  obtain ⟨empty,room,fit,stream,curve⟩ := locatedResult host os (pc-base) (h.toNat%16) st dst v 64 cells old.1.room old.1.fits ran
  obtain ⟨values,counts,chosen,bill,paid,safe⟩ := info
  change cacheAt w g=v.2.cache at chosen
  rw [←group_] at chosen
  refine ⟨empty,transactionEffect s tx idx refs os f g st v.2 i ctx old room fit stream curve values counts chosen ⟨bill,paid,?_⟩ borrowed⟩
  intro j off away
  change (ext.inside (cacheRegion sh)).localPin j=none at off
  rw [group_] at off
  apply safe j off;intro r _
  change (stack.localPin j).bind _=none;rw [away];rfl

end RegScript.NanoBase.RawSpend
