import RegScript.Nano.Operand.Capture
import RegScript.Nano.Meter.MeterViews

set_option maxRecDepth 8192

namespace RegScript.NanoBase.WalkValue
open ControlBranch CandidateProbe ReleaseMachine OperandFrame MeterViews

/-- Factor a continuation at the point where its selected value is
available on the caller-owned row. -/
theorem source_bind (store : Layout (StoreFrame.size bs cs) m) (row : Layout Width m)
    (short : 8≤bs) (fee : Fee m) (sel : Nat) (next : Plan m) (f : Frame m) :
    eval (source store row short fee sel next) f=
      (eval (source store row short fee sel (.action .skip)) f).bind (eval next) := by
  simp only [source,route_eq,eval,run,Option.bind_assoc]
  cases (selector (ArithmeticCall.args bs cs short).left sel).eval (store.get f) with
  | none => rfl
  | some q => simp only [Option.bind_some]

theorem source_fee (s : PresentedFrame.Shape) (bs cs w : Nat)
    (store : Layout (StoreFrame.size bs cs) (PresentedWalk.size s bs cs w))
    (row : Layout Width (PresentedWalk.size s bs cs w)) (short : 8 ≤ bs) (sel : Nat)
    (next : Plan (PresentedWalk.size s bs cs w)) (f : Frame (PresentedWalk.size s bs cs w)) :
    eval (source store row short (PresentedWalk.fee s bs cs w) sel next) f =
      eval (source store row short (fun n => PresentedWalk.cost s bs cs w n 0) sel next) f := by
  rw [source,route_eq,source,route_eq]
  rfl

private theorem counterPin {b c : Nat} (r : Layout k (StoreFrame.size b c))
    (safe : ∀ i,r.localPin ((StoreFrame.counterResult b c).pin i)=none) :
    before r (StoreFrame.counters b c) := by
  apply before_symm
  intro i
  rw [←StoreFrame.counterResult_pin]
  exact safe _

private theorem payloads {s : PresentedFrame.Shape} {bs cs w} {f g : Frame (PresentedWalk.size s bs cs w)}
    (short : 8≤bs) (ok : Stable s bs cs w f g) :
    PayloadSame (ArithmeticCall.args bs cs short).left ((PresentedWalk.store s bs cs w).get f)
      ((PresentedWalk.store s bs cs w).get g) := by
  let st := StoreFrame.store bs cs
  let id : Fin bs := ⟨0,by omega⟩
  constructor
  · intro i j
    exact MeterViews.storeBit ok _ (counterPin (st.register i) (fun k => (StoreFrame.counter_free id cs k).1 i) j)
  · intro b i j
    let id : Fin bs := ⟨b.val,Nat.lt_of_lt_of_le b.isLt short⟩
    exact MeterViews.storeBit ok _ (counterPin ((st.bank id).slots i) (fun k => (StoreFrame.counter_free id cs k).2.2 i) j)
  · intro i
    exact MeterViews.storeBit ok _ (before_symm _ _ (StoreFrame.counters_ordinal bs cs) i)

private theorem same (p : Inputs n cells) (f : Frame n) : PayloadSame p f f := ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl⟩

/-- A mounted selector can read a register, a constant, a loop ordinal
or any valid bank age. Its actual fee and materialized row agree with
the release source, including rejected selectors and short budgets. -/
theorem metered_source (s : PresentedFrame.Shape) (bs cs w : Nat) (short : 8≤bs)
    (row : Layout Width (PresentedWalk.size s bs cs w)) (f : Frame (PresentedWalk.size s bs cs w))
    (st : State) (sel : UInt8) (ord : Option Nat)
    (free : before (PresentedWalk.store s bs cs w) row)
    (rep : StoreHolds (StoreFrame.store bs cs) ((PresentedWalk.store s bs cs w).get f) st)
    (ordinal : (if (PresentedWalk.store s bs cs w).get f (StoreFrame.ordinalPresent bs cs) then
      some (number ((PresentedWalk.store s bs cs w).get f) (StoreFrame.ordinal bs cs)) else none)=ord)
    (ledger : (PresentedWalk.counters s bs cs w).get f=fun i => (ExecMeter.encode (ExecMeter.ofState st)).getLsbD i.val)
    (room : st.remaining<2^32) :
    let src := PresentedWalk.store s bs cs w
    let fee := fun n => PresentedWalk.cost s bs cs w n 0
    Option.Rel (fun g (v : Bytes × State) => valueOf row g=v.1 ∧ StoreHolds (StoreFrame.store bs cs) (src.get g) v.2 ∧
      (PresentedWalk.counters s bs cs w).get g=(fun i => (ExecMeter.encode (ExecMeter.ofState v.2)).getLsbD i.val) ∧
      ∃ bill, Stable s bs cs w f bill ∧ ∀ j,row.localPin j=none → g j=bill j)
      (eval (source src row short fee sel.toNat (.action .skip)) f) (ReleaseMachine.source ord sel st) := by
  dsimp only
  let src := PresentedWalk.store s bs cs w
  let fee := fun n => PresentedWalk.cost s bs cs w n 0
  let lanes := PresentedWalk.counters s bs cs w
  let reader := (ArithmeticCall.args bs cs short).left
  have hold : Holds reader (src.get f) st ord := rep.reader _ short _ _ _ _ ordinal
  have charge (n) : run (fee n) f=eval (PresentedWalk.costPlan s bs cs w n 0) f := correct (PresentedWalk.costPlan s bs cs w n 0) f
  have stable_ n g (ok : run (fee n) f=some g) := stable _ _ _ _ n 0 _ _ ((charge n).symm.trans ok)
  rw [source_capture _ _ _ fee _ _ _ free (fun n g ok => payloads short (stable_ n g ok)),←selector_eq _ _ _ _ hold sel]
  cases selected : (selector reader sel.toNat).eval (src.get f) with
  | none => exact .none
  | some q =>
    simp only [Option.bind_some]
    have cap := (selected_same reader sel.toNat (src.get f) (src.get f) q selected (same _ _)).2
    let cost := q.2.toNat
    have report := MeterViews.report s bs cs w cost 0 f st ledger (by dsimp [cost];omega) room
    rw [←charge] at report
    cases charged_ : run (fee cost) f with
    | none =>
      rw [charged_,Option.map_none] at report
      have no : ¬cost≤st.remaining := by
        intro yes;rw [WalkMeter.chargeState,if_pos yes] at report;contradiction
      rw [charged,debit,if_neg no]
      exact .none
    | some bill =>
      rw [charged_,Option.map_some] at report
      have yes : cost≤st.remaining := by
        by_cases paid : cost≤st.remaining
        · exact paid
        · rw [WalkMeter.chargeState,if_neg paid] at report;contradiction
      rw [WalkMeter.chargeState,if_pos yes,Option.map_some,Option.some.injEq] at report
      rw [charged,debit,if_pos yes]
      apply Option.Rel.some
      let out := row.put bill (fun i => (q.1 i).read (src.get f))
      have preserved := stable_ cost bill charged_
      have unchanged : src.get out=src.get bill := by
        funext i
        have off : row.localPin (src.pin i)=none := free i
        simp [out,Layout.get,Layout.put,off]
      have counters : lanes.get out=lanes.get bill := by
        simp only [lanes,PresentedWalk.counters,Layout.inside_get]
        exact congrArg (StoreFrame.counters bs cs).get unchanged
      refine ⟨?_,?_,?_,bill,preserved,?_⟩
      · change BankProgram.decodeRow 520 (row.get out)=_
        rw [Layout.get_put];rfl
      · change StoreHolds _ (src.get out) _
        rw [unchanged]
        exact ArithmeticCall.preservedStore (values preserved _ rep) _ rfl rfl
      · exact counters.trans report
      · intro j off;change out j=bill j;simp [out,Layout.put,off]

end RegScript.NanoBase.WalkValue
