import RegScript.Nano.Hashing.HashPosition
import RegScript.Nano.Path.Workspace
import RegScript.Nano.Mounted.Depth
import RegScript.Nano.Operand.Bounds

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace RegScript.NanoBase.MountedTrace
open OperandFrame PresentedExecution TapeRefinement MeterViews WalkHashOps ControlBranch ReleaseMachine

private abbrev cs := RawSpend.cells

/-- CHAIN reads the start and state before reading the variable prefix. -/
def HashRows (w : Layout width m) (f g : Frame m) : Prop :=
  ((data w).inside node).get g=((data w).inside node).get f ∧ ((data w).inside indexRow).get g=((data w).inside indexRow).get f

theorem HashRows.trans (u : HashRows w f g) (v : HashRows w g h) : HashRows w f h := ⟨v.1.trans u.1,v.2.trans u.2⟩

private theorem relate {x : Option α} {y : Option β} {a : α → Option γ} {b : β → Option δ}
    (first : Option.Rel p x y) (next : ∀ u v,y=some v → p u v → Option.Rel q (a u) (b v)) : Option.Rel q (x.bind a) (y.bind b) := by
  cases first with | none => exact .none | some good => exact next _ _ rfl good

theorem gatherScalar (i : Input s extra) (regions : BorrowedRegions i) (refs os) (o pc len : Nat)
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (positioned : Positioned (ports s extra) o pc len os f) (pre : Bytes) (sel : UInt8) (cap : Nat) (limit : cap≤1024)
    (encoded : Prefix (hashArea s extra) f pre) (next : Nat → Plan (M s extra)) (finish_ : Bytes → ReleaseMachine.State → Option α)
    (result : Frame (M s extra) → α → Prop)
    (cont : ∀ g x t,ReleaseMachine.source os.head? sel st=some (x,t) → holds i refs os g t → Positioned (ports s extra) o pc len os g → Prefix (hashArea s extra) g (pre++x) →
      HashRows (hashArea s extra) f g → pre.length+x.length≤cap → Option.Rel result (eval (next (pre.length+x.length)) g) (finish_ x t)) :
    let w := hashArea s extra
    let value := (data w).inside temp
    let table := (data w).inside buffer
    Option.Rel result (eval (WalkValue.source (MountedSeed.store s extra) value (by decide)
      (PresentedWalk.fee s 64 cs (workspace extra)) sel.toNat (.word (rowSize value.pin) 520 fun n =>
        if pre.length+n≤cap then WalkSegments.append value table cap pre.length n (next (pre.length+n)) else WalkValue.fail)) f)
      ((ReleaseMachine.source os.head? sel st).bind (fun q => if pre.length+q.1.length≤cap then finish_ q.1 q.2 else none)) := by
  intro w row table
  let r := (Product.left Data WalkSha.width).inside temp
  have aligned : w.inside r=row := (Layout.inside_assoc ..).symm
  have get := hashOperand i regions r refs os f st sel old positioned
  rw [show (hashArea s extra).inside r=row from aligned] at get
  rw [WalkValue.source_bind]
  apply relate get
  rintro g ⟨x,t⟩ got ⟨selRow,held,paid,stable,keep⟩
  have fits := (sourceResult st old.1.fits os.head? sel x t got).1
  rw [TapeInvocation.selectWord _ 520 x.length _ g ((value_length row g).trans (congrArg List.length selRow)) fits]
  by_cases room : pre.length+x.length≤cap
  · simp only [if_pos room]
    have saved {k : Nat} (a : Layout k Data) (off : before a temp) : ((data w).inside a).get g=((data w).inside a).get f := by
      have first : ((data w).inside a).get g=((data w).inside a).get paid := funext fun j => keep _ (embedding_before _ _ _ off j)
      exact first.trans (congrArg (fun v => a.get ((Product.left Data WalkSha.width).get v)) (hashRetained s extra stable))
    have input := (prefix_encoded w g pre).mp (keepPrefix encoded (saved _ bufferTemp))
    have apart : before row table := before_symm _ _ (embedding_before _ _ _ bufferTemp)
    obtain ⟨z,ran,prefix_,outside⟩ := WalkSegments.append_eq row table apart pre x g cap (next _) input selRow fits ⟨by omega,room⟩
    rw [ran]
    have sc : holds i refs os z t := hashState i regions refs os g z t held (fun j off => outside j (by
      change (((hashArea s extra).localPin j).bind _).bind _=none;rw [off];rfl))
    have posG : Positioned (ports s extra) o pc len os g := by
      apply hashSubPosition s extra r paid g _ (MeterViews.positioned stable positioned)
      rw [show (hashArea s extra).inside r=row from aligned];exact keep
    have posZ := hashPosition s extra g z (fun j off => outside j (by
      change (((hashArea s extra).localPin j).bind _).bind _=none;rw [off];rfl)) posG
    have last {k : Nat} (a : Layout k Data) (h : before buffer a) : ((data w).inside a).get z=((data w).inside a).get g :=
      funext fun j => outside _ (embedding_before (data w) a buffer (before_symm _ _ h) j)
    exact cont z x t got sc posZ ((prefix_encoded w z (pre++x)).mpr prefix_)
      ⟨(last _ bufferNode).trans (saved _ nodeTemp),(last _ bufferIndex).trans (saved _ indexTemp)⟩ room
  · simp only [if_neg room];exact .none

end RegScript.NanoBase.MountedTrace
