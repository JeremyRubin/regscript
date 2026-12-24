import RegScript.Nano.Mounted.Equal
import RegScript.Nano.Mounted.Depth

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkEqual
open CandidateProbe OperandFrame MountedTrace PresentedExecution MeterViews
private abbrev cs := RawSpend.cells

def row (s : PresentedFrame.Shape) (extra : Nat) (right : Bool) : Layout Width (M s extra) :=
  let base := (PresentedWalk.arithmetic s 64 cs (workspace extra)).inside MeteredArithmetic.caller
  (base.inside (if right then ArithmeticFrame.second else ArithmeticFrame.first)).inside (Product.left Width 64)

theorem rowOutside {s : PresentedFrame.Shape} {extra : Nat} (right : Bool) {port : Layout n (M s extra)}
    (separated : before port (PresentedWalk.arithmetic s 64 cs (workspace extra))) : before port (row s extra right) :=
  outside_embedding _ _ _ (outside_embedding _ _ _ (outside_embedding _ _ _ separated))

theorem storeRow (s : PresentedFrame.Shape) (extra : Nat) (right : Bool) :
    before (MountedSeed.store s extra) (row s extra right) := by
  let m := StoreFrame.size 64 cs
  let bundle := (PresentedWalk.arithmetic s 64 cs (workspace extra)).inside MeteredArithmetic.caller
  let which : Layout TransferWidth (ArithmeticFrame.Size m 8 8) := if right then ArithmeticFrame.second else ArithmeticFrame.first
  have apart : before (ArithmeticFrame.state (n:=m) (nx:=8) (ny:=8)) which := by
    intro j
    have bounded := j.isLt
    cases right <;> simp [which,ArithmeticFrame.state,ArithmeticFrame.first,ArithmeticFrame.second,Layout.slice] <;> omega
  exact outside_embedding _ _ _ (embedding_before bundle _ which apart)

theorem separateRows (s : PresentedFrame.Shape) (extra : Nat) : before (row s extra false) (row s extra true) := by
  let m := StoreFrame.size 64 cs
  let bundle := (PresentedWalk.arithmetic s 64 cs (workspace extra)).inside MeteredArithmetic.caller
  have separate : before (ArithmeticFrame.first (n:=m) (nx:=8) (ny:=8)) ArithmeticFrame.second := by
    intro j
    have size := j.isLt
    simp [ArithmeticFrame.first,ArithmeticFrame.second,Layout.slice]
    omega
  have across := embedding_before bundle _ _ separate
  exact outside_embedding _ _ _ (fun j => across ((Product.left Width 64).pin j))

theorem rowMeter (s : PresentedFrame.Shape) (extra : Nat) (which : Bool) :
    before (row s extra which) (PresentedWalk.counters s 64 cs (workspace extra)) ∧
    before (row s extra which) (PresentedWalk.meter s 64 cs (workspace extra)) :=
  ⟨outside_embedding _ _ _ (before_symm _ _ (storeRow s extra which)),
    before_symm _ _ (rowOutside which (PresentedWalk.meter_arithmetic s 64 cs (workspace extra)))⟩

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells

/-- Replacing either temporary row preserves the authenticated machine.
This is the inline-literal branch of VERIFY_EQUAL. -/
theorem putRow (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (right : Bool) (x : Frame Width)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))) :
    holds i refs os ((row s extra right).put f x) st := by
  let w := workspace extra
  let r := row s extra right
  let g := r.put f x
  have read {n} (port : Layout n (M s extra)) (free : before port r) : port.get g=port.get f :=
    funext fun j => by simp [g,Layout.get,Layout.put,free j]
  have store := read (MountedSeed.store s extra) (storeRow s extra right)
  have lanes : (PresentedWalk.counters s 64 cs w).get g=(PresentedWalk.counters s 64 cs w).get f :=
    congrArg (fun a => (StoreFrame.counters 64 cs).get a) store
  have meter : ExecMeter.unpack (bits ((PresentedWalk.counters s 64 cs w).get g))=ExecMeter.ofState st := by
    rw [lanes,old.1.counters]
    have packed (a : BitVec 128) : bits (fun j : Fin 128 => a.getLsbD j.val)=a := BitVec.eq_of_getLsbD_eq fun j h => bits_at _ ⟨j,h⟩
    rw [packed,ExecMeter.unpack_encode]
  exact dataEffect s extra i refs os f g st st old (store.symm ▸ old.1.ages) rfl
    (store.symm ▸ old.1.values) old.1.fits meter old.1.room rfl rfl rfl
    (read _ (rowOutside right (PresentedWalk.scanned_arithmetic s 64 cs w)))
    (read _ (rowOutside right (PresentedWalk.extension_arithmetic s 64 cs w)))
    (fun j n b => read _ (rowOutside right (PresentedWalk.controlField_arithmetic s 64 cs w j n b)))
    (fun slot used => read _ (rowOutside right (borrow slot used)))

end RegScript.NanoBase.WalkEqual
