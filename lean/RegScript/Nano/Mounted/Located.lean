import RegScript.Nano.Control.LocatedCommit
import RegScript.Nano.Site.Inputs
import RegScript.Nano.Mounted.Site

namespace RegScript.NanoBase.WalkTransaction
open ControlBranch CandidateProbe OperandFrame ReleaseMachine TransactionFields VM

set_option maxRecDepth 8192

private theorem locatedMeter (p : WalkPayload.Ports n m bs cs) (stack : 0<bs) (w : Layout width m)
    (separate : before w p.store) (dst : Option (Fin 15)) (f g : Frame m)
    (keep : ∀ j,w.localPin j=none → awayRegister p dst j → g j=f j) :
    (p.store.inside (StoreFrame.counters bs cs)).get g=(p.store.inside (StoreFrame.counters bs cs)).get f := by
  funext i
  let bit := (StoreFrame.counters bs cs).pin i
  apply keep _ (before_symm w p.store separate bit)
  intro k _
  change (p.store.localPin (p.store.pin bit)).bind _=none
  rw [p.store.read_pin,Option.bind_some]
  dsimp only [bit];rw [←StoreFrame.counterResult_pin]
  exact (StoreFrame.counter_free ⟨0,stack⟩ cs _).1 k

private theorem locatedCounts (st : State) (dst : Option (Fin 15)) (v : Nat) :
    ExecMeter.ofState (locatedState dst v st)=ExecMeter.ofState st := by cases dst <;> rfl

/-- The mounted HERE and SAVE opcodes charge the live main length,
search the authenticated instruction tree with its active ordinals,
and publish the exact release register, ledger and signature cache. -/
theorem mounted_located (s : PresentedFrame.Shape) (cells extra : Nat)
    (work : Layout width (PresentedExecution.workspace extra)) {t : Shape} (raw : Layout (total t*8) (PresentedExecution.Machine s cells extra))
    {ann : Option Nat} (leaf : Fin 32 → BytePins (PresentedExecution.Machine s cells extra))
    (annex : Fin (ann.getD 0) → BytePins (PresentedExecution.Machine s cells extra))
    (fallback : UInt8 → Nat → Nat → Plan (PresentedExecution.Machine s cells extra)) (h : UInt8) (family : h.toNat/16=11)
    (dst : Option (Fin 15)) (a : Frame (PresentedAdmission.size s)) (d : ReleaseControl.Directory)
    (base pc : Nat) (origin : base≤pc) (refs : TapeRefinement.Ordinals _) (os : List Nat) (parsed : List ReleaseControl.Instr)
    (scan : ReleaseControl.scan d false d.main=.code parsed) (focus : ReleaseSite.Focus (pc-base) os.reverse parsed)
    (window : WalkSite.MainWindow s a d base) (cap : d.main.length≤4000000)
    (f : Frame (PresentedExecution.Machine s cells extra)) (host : ReleaseMachine.Host) (size : host.mainSize=d.main.length)
    (real : host.siteAt os (pc-base)=ReleaseSite.siteAt d os (pc-base))
    (dstHeader : Nat) (st : State) (rest : Bytes) (code_ : st.code=locatedArgs dst++rest) (room : st.remaining<2^32) :
    let span := PresentedExecution.workspace extra
    let p := PresentedExecution.ports s cells extra
    let tape := PresentedWalk.pins s 64 cells span
    let w := (PresentedWalk.extension s 64 cells span).inside work
    let words := fun row => (PresentedWalk.word s 64 cells span row).pin
    let here := WalkSite.plan tape (words DirectoryMachine.position) (words DirectoryMachine.mainSize)
    let lanes := PresentedWalk.counters s 64 cells span
    let charge := fun t : State => fun i : Fin 128 => (ExecMeter.encode (ExecMeter.ofState t)).getLsbD i.val
    MountedDirectory.Result s a d (p.source.get f) false → CursorState.Bindings tape refs os f → TapeRefinement.Ordered tape refs →
    octet f (code p (pc+1))=0x1b → octet f (code p (pc+2))=(if dst.isSome then 0xfe else 0xff) →
    (∀ i,dst=some i → octet f (code p (pc+3))=i.val.toUInt8) →
    StoreHolds (StoreFrame.store 64 cells) (p.store.get f) st → lanes.get f=charge st → cacheAt w f=st.cache →
    Option.Rel (fun g (v : Unit × State) =>
      StoreHolds (StoreFrame.store 64 cells) (p.store.get g) v.2 ∧ lanes.get g=charge v.2 ∧ cacheAt w g=v.2.cache ∧
      ∃ bill,MeterViews.Stable s 64 cells span f bill ∧ ∀ j,w.localPin j=none → awayRegister p dst j → g j=bill j)
      (run (lower (plan p w raw leaf annex (by decide) (words DirectoryMachine.mainSize) here fallback h pc (1+(locatedArgs dst).length))) f)
      (sourcePolicy host os (pc-base) dstHeader st) := by
  dsimp only
  intro records binds order cmd tag sel rep counts cached
  let span := PresentedExecution.workspace extra
  let p := PresentedExecution.ports s cells extra
  let tape := PresentedWalk.pins s 64 cells span
  let ext := PresentedWalk.extension s 64 cells span
  let w := ext.inside work
  let words := fun r => (PresentedWalk.word s 64 cells span r).pin
  let locate := WalkSite.plan tape (words DirectoryMachine.position) (words DirectoryMachine.mainSize)
  let lanes := PresentedWalk.counters s 64 cells span
  let fuel := units d.main.length
  let fee := PresentedWalk.costPlan s 64 cells span fuel 0
  let st' := {st with remaining:=st.remaining-fuel,code:=rest}
  have sep : before w p.store := fun i => PresentedWalk.extension_store s 64 cells span (work.pin i)
  have ledger := MeterViews.report s 64 cells span fuel 0 f st counts (by dsimp [fuel,units];omega) room
  have paid : run (p.fee fuel) f=eval fee f := correct fee f
  have amount : number f (words DirectoryMachine.mainSize)=d.main.length :=
    (MountedMain.onFrame s 64 cells span f DirectoryMachine.mainSize).trans
      ((congrArg (fun v => DirectoryMachine.val (MountedScan.registers s v) DirectoryMachine.mainSize) records.2).trans window.size)
  rw [correct,located_gate p w raw leaf annex (by decide) _ locate fallback h pc dst f family cmd tag sel d.main.length amount cap,
    located_source host os (pc-base) dstHeader st dst rest code_,size,real,paid]
  change Option.Rel _ ((eval fee f).bind _) (if fuel≤st.remaining then _ else none)
  change (eval fee f).map lanes.get=_ at ledger
  cases billed : eval fee f with
  | none =>
    rw [billed,Option.map_none] at ledger
    by_cases funded : fuel≤st.remaining
    · rw [WalkMeter.chargeState,if_pos funded,Option.map_some] at ledger;contradiction
    · rw [if_neg funded];exact .none
  | some bill =>
    rw [billed,Option.map_some] at ledger
    by_cases funded : fuel≤st.remaining
    case neg => rw [WalkMeter.chargeState,if_neg funded,Option.map_none] at ledger;contradiction
    rw [WalkMeter.chargeState,if_pos funded,Option.map_some,Option.some.injEq] at ledger
    rw [if_pos funded,Option.bind_some]
    have stable := MeterViews.stable s 64 cells span fuel 0 f bill billed
    have search := WalkSite.mountedLocate s 64 cells span work f bill a d base pc refs os parsed scan focus origin window records binds order stable
    have values := ArithmeticCall.preservedStore (MeterViews.values stable st rep) st' rfl rfl
    have same : cacheAt w bill=cacheAt w f := by
      have x := MeterViews.external stable
      have zone {k} (l : Layout k (PresentedExecution.workspace extra)) : (ext.inside l).get bill=(ext.inside l).get f := by
        rw [Layout.inside_get,Layout.inside_get,x]
      apply cache_eq_of_view
      have a : (site w).get bill=(site w).get f := zone (site work)
      have b : (mask w).get bill=(mask w).get f := zone (mask work)
      have c (i) : (slot w i).get bill=(slot w i).get f := zone (slot work i)
      simp only [cacheAt,SiteCache.physical_view,SiteCache.view,a,b,c]
    have install := commitSite p w (by decide) dst bill st' (locate pc (nextSite w)) _ values sep (same.trans cached) search
    change Option.Rel _ ((eval (locate pc (nextSite w)) bill).bind (eval (locatedTail p w (by decide) dst))) _
    generalize done_ : ((eval (locate pc (nextSite w)) bill).bind (eval (locatedTail p w (by decide) dst)))=out at install ⊢
    cases index : ReleaseSite.siteAt d os (pc-base) with
    | none =>
      rw [index] at install
      cases install;exact .none
    | some v =>
      rw [index,Option.bind_some] at install
      simp only [Option.bind_some]
      by_cases valid : v<0xffffffff
      · rw [if_pos valid] at install ⊢
        cases install with
        | some ok =>
          obtain ⟨store,chosen,keep⟩ := ok
          refine .some ⟨store,?_,chosen,bill,stable,keep⟩
          have held := locatedMeter p (by decide) w sep dst _ _ keep
          change lanes.get _=fun i => (ExecMeter.encode (ExecMeter.ofState (locatedState dst v st'))).getLsbD i.val
          rw [locatedCounts,show lanes.get _=lanes.get bill from held,ledger]
          simp [st',WalkMeter.paid,ExecMeter.ofState]
      · rw [if_neg valid] at install ⊢
        cases install;exact .none

end RegScript.NanoBase.WalkTransaction
