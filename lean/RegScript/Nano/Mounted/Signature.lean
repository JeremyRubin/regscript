import RegScript.Nano.Signature.Step
import RegScript.Nano.Meter.MeterViews
import RegScript.Nano.Presented.Execution

namespace RegScript.NanoBase.WalkTransaction
open ControlBranch CandidateProbe TransactionFields ReleaseMachine OperandFrame

set_option maxRecDepth 8192

private theorem mapRelation {rel other : α → β → Prop} {left : Option α} {right : Option β}
    (input : Option.Rel rel left right) (imp : ∀ a b,rel a b → other a b) : Option.Rel other left right := by
  cases input with
  | none => exact .none
  | some ok => exact .some (imp _ _ ok)

private def wires (sc : Layout k m) (input : Fin b → BytePins k) : Fin b → BytePins m :=
  fun i j => sc.pin (input i j)

private theorem leanBytes (sc : Layout k m) (input : Fin b → BytePins k) (f : Frame m) :
    (List.ofFn (wires sc input)).map (octet f)=(List.ofFn input).map (octet (sc.get f)) := by
  simp only [List.map_ofFn];rfl

private theorem mapCache (w : Layout width n) (outer : Layout n m) (f g : Frame m) (same : outer.get g=outer.get f) :
    SiteCache.physical (site (outer.inside w)) (mask (outer.inside w)) (slot (outer.inside w)) g=
      SiteCache.physical (site (outer.inside w)) (mask (outer.inside w)) (slot (outer.inside w)) f := by
  have field {k : Nat} (a : Layout k n) : (outer.inside a).get g=(outer.inside a).get f := by
    simp only [Layout.inside_get,same]
  have s : (site (outer.inside w)).get g=(site (outer.inside w)).get f := field (site w)
  have b : (mask (outer.inside w)).get g=(mask (outer.inside w)).get f := field (mask w)
  have d (i) : (slot (outer.inside w) i).get g=(slot (outer.inside w) i).get f := field (slot w i)
  apply cache_eq_of_view
  simp only [SiteCache.physical_view,SiteCache.view,s,b,d]

private theorem keepMeter (st : Layout (StoreFrame.size bs cs) m) (w : Layout width m)
    (stack : 0<bs) (away : before w st) (f g : Frame m)
    (keep : ∀ j,w.localPin j=none → StoreFrame.unrelated ((StoreFrame.store bs cs).embed st) ⟨0,stack⟩ j → g j=f j) :
    (st.inside (StoreFrame.counters bs cs)).get g=(st.inside (StoreFrame.counters bs cs)).get f := by
  funext j
  let k := (StoreFrame.counters bs cs).pin j
  change g (st.pin k)=f (st.pin k)
  apply keep _ (before_symm w st away k)
  change StoreFrame.unrelated ((StoreFrame.store bs cs).embed st) ⟨0,stack⟩ (st.pin ((StoreFrame.counters bs cs).pin j))
  rw [←StoreFrame.counterResult_pin]
  exact StoreFrame.stable_pin st stack (valueRow w) (fun _ => (valueRow w).pin live) _ (StoreFrame.counter_free ⟨0,stack⟩ cs _)

/-- Mount the transaction/cache lanes in the caller's extension, and
borrow leaf, annex and opcode bytes from the authenticated scan. The
actual public meter establishes the fee and preserves all inputs. -/
theorem mounted_signature (s : PresentedFrame.Shape) (cells extra : Nat)
    (tx : RegScript.Host.Tx) (idx : UInt32) (active : idx.toNat<(shape tx).inputs.length) (leaf : Bytes) (ann : Option Bytes)
    (raw : Layout (total (shape tx)*8) (PresentedExecution.workspace extra))
    (work : Layout width (PresentedExecution.workspace extra)) (different : before raw work)
    (leafSlice : Fin 32 → BytePins (PresentedScan.size s))
    (annSlice : Fin ((ann.map List.length).getD 0) → BytePins (PresentedScan.size s))
    (mainSize : Fin 32 → Fin (PresentedExecution.Machine s cells extra))
    (here : Nat → Layout 32 (PresentedExecution.Machine s cells extra) → Plan (PresentedExecution.Machine s cells extra))
    (fallback : UInt8 → Nat → Nat → Plan (PresentedExecution.Machine s cells extra)) (h : UInt8) (high : h.toNat/16=13)
    (pc : Nat) (f : Frame (PresentedExecution.Machine s cells extra)) (host : ReleaseMachine.Host)
    (ord : Option Nat) (st : State) (flag : UInt8) (rest : Bytes) (head_ : st.code=flag::rest)
    (real : ∀ site flag,host.context.sighash site flag=RegScript.Host.sighash Hash.sha256 tx idx leaf ann site flag)
    (room : st.remaining<2^32) :
    let span := PresentedExecution.workspace extra
    let ports := PresentedExecution.ports s cells extra
    let ext := PresentedWalk.extension s 64 cells span
    let ledger := PresentedWalk.counters s 64 cells span
    let r := ext.inside raw
    let w := ext.inside work
    let l := wires ports.source leafSlice
    let a := wires ports.source annSlice
    let charge := fun t : State => fun i : Fin 128 => (ExecMeter.encode (ExecMeter.ofState t)).getLsbD i.val
    ledger.get f=charge st →
    octet (ports.source.get f) (ports.code (pc+1))=flag →
    Ready ports tx idx leaf ann r l a w f st →
    Option.Rel (fun g v =>
      StoreHolds (StoreFrame.store 64 cells) (ports.store.get g) v.2 ∧
      v.2.cache=SiteCache.physical (site w) (mask w) (slot w) g ∧ ledger.get g=charge v.2 ∧
      ∃ bill,MeterViews.Stable s 64 cells span f bill ∧ ∀ j,w.localPin j=none →
        StoreFrame.unrelated ((StoreFrame.store 64 cells).embed ports.store) ⟨0,by decide⟩ j → g j=bill j)
      (run (lower (plan ports w r l a (by decide) mainSize here fallback h pc 2)) f)
      (ReleaseMachine.sigHash true host ord (h.toNat%16) st) := by
  dsimp only
  intro ledger byte state
  let span := PresentedExecution.workspace extra
  let ports := PresentedExecution.ports s cells extra
  let ext := PresentedWalk.extension s 64 cells span
  let sc := PresentedWalk.scanned s 64 cells span
  let grid := PresentedWalk.store s 64 cells span
  let lanes := PresentedWalk.counters s 64 cells span
  let ww := ext.inside work
  let rr := ext.inside raw
  let lv := wires sc leafSlice
  let av := wires sc annSlice
  let fee := PresentedWalk.costPlan s 64 cells span 25 0
  have eqn : ∀ x,run (ports.fee 25) x=eval fee x := fun x => correct fee x
  have report := MeterViews.report s 64 cells span 25 0 f st ledger (by decide) room
  have paid : (run (ports.fee 25) f).isSome=decide (25≤st.remaining) := by
    rw [eqn]
    have eq := congrArg Option.isSome report
    by_cases enough : 25≤st.remaining <;> simpa only [Option.isSome_map,WalkMeter.chargeState,enough,if_true,if_false,
      Option.isSome_some,Option.isSome_none,decide_true,decide_false] using eq
  have scOff : before sc ww := outside_embedding ext work sc (PresentedWalk.scanned_extension s 64 cells span)
  have away : before ww grid := fun i => PresentedWalk.extension_store s 64 cells span (work.pin i)
  have preparation (g : Frame (PresentedExecution.Machine s cells extra)) (metered : run (ports.fee 25) f=some g) :
      octet g (fun j => ports.source.pin (ports.code (pc+1) j))=flag ∧
        Ready ports tx idx leaf ann rr lv av ww g {st with code:=rest,remaining:=st.remaining-25} := by
    have change_ := MeterViews.stable _ _ _ _ 25 0 _ _ ((eqn f).symm.trans metered)
    have scanned := MeterViews.scanned change_
    have outer := MeterViews.external change_
    have val := MeterViews.values change_ st state.store
    refine ⟨?_,?_,?_,?_,ArithmeticCall.preservedStore val _ rfl rfl,?_⟩
    · change octet (sc.get g) (ports.code (pc+1))=flag
      rw [scanned];exact byte
    · change raw.get (ext.get g)=_
      rw [outer];exact state.encoded
    · rw [leanBytes,scanned,←leanBytes];exact state.digest
    · rw [leanBytes,scanned,←leanBytes];exact state.annex
    · exact state.cache.trans (mapCache work ext f g outer).symm
  have step := signature_step ports (by decide) tx idx active leaf ann rr lv av ww (embedding_before ext _ _ different)
    (fun i j => scOff (leafSlice i j)) (fun i j => scOff (annSlice i j)) away mainSize here fallback h high pc f host ord st flag rest head_ real paid preparation
  apply mapRelation step
  intro g pair rel
  obtain ⟨store,cache,bill,charged,updated,keep⟩ := rel
  rw [eqn] at charged
  refine ⟨store,cache,?_,bill,MeterViews.stable _ _ _ _ 25 0 f bill charged,keep⟩
  rw [charged,Option.map_some] at report
  by_cases enough : 25≤st.remaining
  · rw [WalkMeter.chargeState,if_pos enough,Option.map_some,Option.some.injEq] at report
    have saved : lanes.get g=lanes.get bill := keepMeter grid ww (by decide) away bill g keep
    change lanes.get g=_
    rw [saved,report,updated];rfl
  · rw [WalkMeter.chargeState,if_neg enough] at report;contradiction

end RegScript.NanoBase.WalkTransaction
