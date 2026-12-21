import RegScript.Nano.Storage.BorrowedRegions
import RegScript.Nano.Stack.StackStages
import RegScript.Nano.Values.EqualRows
import RegScript.Nano.Values.EncodingSource

set_option maxRecDepth 8192
set_option maxHeartbeats 300000
namespace RegScript.NanoBase.WalkEncoding
open OperandFrame CandidateProbe RowEncoding MountedTrace MeterViews PresentedExecution ControlBranch
private abbrev cs := RawSpend.cells

private theorem sequence (st : Layout (StoreFrame.size bs cells) m) (l r : Layout Width m)
    (free : before l r) (short : 8≤bs) (cost : Nat → Body m) (dst : Nat) (op : Op) (n : Nat) (a : Frame m) :
    eval (kernel st l r free short cost dst op n) a=((transfer l r free op n).evaluate a).bind
      (fun z => eval (.branch (r.pin ⟨0,by decide⟩) (.word (rowSize r.pin) 9 fun width =>
        (.action (cost (tariff op n width)) : Plan m).seq (WalkValue.write st r (by omega) dst)) WalkValue.fail) z) := rfl

private theorem outputValue (r : Layout Width m) (f : Frame m) (v : Bytes) (fits : v.length≤520) :
    valueOf r (r.put f (serialized (some v)))=v := by
  change BankProgram.decodeRow 520 (r.get (r.put f _))=_
  rw [Layout.get_put,serialized_value v fits,BankProgram.decode_encode _ _ fits fits]

theorem kernel_eq (st : Layout (StoreFrame.size bs cells) m) (l r : Layout Width m) (apart : before l r)
    (short : 8≤bs) (fee : Nat → Body m) (dst : Nat) (op : Op) (input : Bytes) (f : Frame m)
    (read : valueOf l f=input) :
    eval (kernel st l r apart short fee dst op input.length) f=
      (result op input).bind (fun v =>
        (run (fee (tariff op input.length v.length)) (r.put f (serialized (some v)))).bind
          (eval (WalkValue.write st r (by omega) dst))) := by
  rw [sequence]
  rw [transferState l r apart op input.length f (congrArg List.length read),read,Option.bind_some]
  cases got : result op input with
  | none =>
    have bit : (r.put f (serialized none)) (r.pin ⟨0,by decide⟩)=false :=
      congrFun (Layout.get_put r f (serialized none)) ⟨0,by decide⟩
    rw [eval,if_neg (by rw [bit];decide)]
    rfl
  | some v =>
    let g := r.put f (serialized (some v))
    have bit : g (r.pin ⟨0,by decide⟩)=true := congrFun (Layout.get_put r f (serialized (some v))) ⟨0,by decide⟩
    have size := resultBound op input v got
    have n : number g (rowSize r.pin)=v.length :=
      (value_length r g).trans (congrArg List.length (outputValue r f v (by omega)))
    rw [eval,if_pos bit,TapeInvocation.selectWord (rowSize r.pin) 9 v.length _ g n size]
    rfl

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells
  ControlBranch.eval WalkValue.write

private theorem paidWrite (i : Input s extra) (refs os) (g : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os g st) (safe : BorrowedRegions i) (dst fee : Nat) (fuel : fee<2^32)
    (v : Bytes) (bounded : v.length≤520) (stored : valueOf (WalkEqual.row s extra true) g=v) :
    let right := WalkEqual.row s extra true
    let store := MountedSeed.store s extra
    Option.Rel (holds i refs os)
      ((run (PresentedWalk.cost s 64 cs (workspace extra) fee 0) g).bind (eval (WalkValue.write store right (by decide) dst)))
      ((WalkMeter.chargeState st fee 0).bind (fun t => (ReleaseMachine.write dst v t).map Prod.snd)) := by
  let right := WalkEqual.row s extra true
  let cost := PresentedWalk.costPlan s 64 cs (workspace extra) fee 0
  have meter := charge i safe.meter refs os g st old fee 0 fuel
  have debit : run (PresentedWalk.cost s 64 cs (workspace extra) fee 0) g=eval cost g := correct cost g
  rw [debit]
  refine thenStep meter _ _ ?_
  intro paid t billing _ held
  have stable := MeterViews.stable s 64 cs (workspace extra) fee 0 g paid billing
  have same := view stable right (WalkEqual.rowMeter s extra true).1 (WalkEqual.rowMeter s extra true).2
  exact writeRow i refs os paid t right (before_symm _ _ (WalkEqual.storeRow s extra true)) held.1 dst v
    ((congrArg (BankProgram.decodeRow 520) same).trans stored) bounded safe.store

/-- The mounted codec writes the format's exact bytes to its destination
and takes the specified fee. A missing encoding fails before the debit. -/
theorem kernelStep (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (safe : BorrowedRegions i) (op : Op) (dst : Nat)
    (input : Bytes) (read : valueOf (WalkEqual.row s extra false) f=input) (bounded : input.length≤520) :
    let left := WalkEqual.row s extra false
    let right := WalkEqual.row s extra true
    let fee := fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0
    Option.Rel (holds i refs os)
      (eval (kernel (MountedSeed.store s extra) left right (WalkEqual.separateRows s extra)
        (by decide) fee dst op input.length) f)
      (publish op dst input st) := by
  dsimp only
  rw [kernel_eq _ _ _ _ _ _ _ _ _ _ read]
  dsimp only [publish,bind]
  cases got : result op input with
  | none => exact .none
  | some v =>
    let fee := tariff op input.length v.length
    have short := resultBound op input v got
    have fits : v.length≤520 := by omega
    have fuel : fee<2^32 := by cases op <;> dsimp [fee,tariff,VM.units] <;> omega
    have held := WalkEqual.putRow i refs os f st old true (serialized (some v)) safe.arithmetic
    exact paidWrite i refs os _ st held safe dst fee fuel v fits (outputValue _ f v fits)

end RegScript.NanoBase.WalkEncoding
