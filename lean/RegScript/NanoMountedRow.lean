import RegScript.NanoMountedBankChange
import RegScript.NanoWalkWrite
import RegScript.NanoWriteBounds

set_option maxRecDepth 8192
set_option maxHeartbeats 550000

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch ReleaseMachine

private abbrev cs := RawSpend.cells

/-- The shared temporary used for stack values and operand boundaries. -/
def rowTemp (s : PresentedFrame.Shape) (bs cs w : Nat) : Layout Width (PresentedWalk.size s bs cs w) :=
  (((PresentedWalk.arithmetic s bs cs w).inside MeteredArithmetic.caller).inside ArithmeticFrame.first).inside (Product.left Width 64)

private theorem first_state (n nx ny : Nat) : before (ArithmeticFrame.first (n:=n) (nx:=nx) (ny:=ny)) ArithmeticFrame.state := by
  intro j
  simp [ArithmeticFrame.first,ArithmeticFrame.state,Layout.slice]

private theorem subrow (p : Layout n m) (q : Layout w m) (field : Layout v n) (disjoint : before p q) : before (p.inside field) q :=
  fun j => disjoint (field.pin j)

theorem rowTemp_store (s : PresentedFrame.Shape) (bs cs w : Nat) :
    before (rowTemp s bs cs w) (PresentedWalk.store s bs cs w) := by
  let root := (PresentedWalk.arithmetic s bs cs w).inside MeteredArithmetic.caller
  have apart : before (root.inside ArithmeticFrame.first) (root.inside ArithmeticFrame.state) := embedding_before root _ _ (first_state _ _ _)
  change before ((root.inside ArithmeticFrame.first).inside (Product.left Width 64)) (root.inside ArithmeticFrame.state)
  exact subrow _ _ (Product.left Width 64) apart

theorem beforeStore (s : PresentedFrame.Shape) (bs cs w : Nat) (l : Layout n (PresentedWalk.size s bs cs w))
    (off : before l (PresentedWalk.arithmetic s bs cs w)) : before l (PresentedWalk.store s bs cs w) :=
  outside_embedding _ _ l (outside_embedding _ _ l off)

theorem beforeRow (s : PresentedFrame.Shape) (bs cs w : Nat) (l : Layout n (PresentedWalk.size s bs cs w))
    (away : before l (PresentedWalk.arithmetic s bs cs w)) : before l (rowTemp s bs cs w) :=
  outside_embedding _ _ l (outside_embedding _ _ l (outside_embedding _ _ l away))

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells

theorem tempValue (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (value : Frame Width)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))) :
    holds i refs os ((rowTemp s 64 cs (workspace extra)).put f value) st := by
  let w := workspace extra
  let temp := rowTemp s 64 cs w
  let g := temp.put f value
  have same {n} (p : Layout n (M s extra)) (off : before p temp) : p.get g=p.get f := by
    funext j;simp [g,Layout.get,Layout.put,off j]
  have unchanged := same (MountedSeed.store s extra) (before_symm _ _ (rowTemp_store s 64 cs w))
  have counters : (PresentedWalk.counters s 64 cs w).get g=(PresentedWalk.counters s 64 cs w).get f :=
    congrArg (fun a => (StoreFrame.counters 64 cs).get a) unchanged
  have meter : ExecMeter.unpack (bits ((PresentedWalk.counters s 64 cs w).get g))=ExecMeter.ofState st := by
    rw [counters,old.1.counters]
    have packed (x : BitVec 128) : bits (fun i : Fin 128 => x.getLsbD i.val)=x :=
      BitVec.eq_of_getLsbD_eq fun j h => bits_at _ ⟨j,h⟩
    rw [packed,ExecMeter.unpack_encode]
  apply dataEffect s extra i refs os f g st st old (unchanged.symm ▸ old.1.values) old.1.fits meter old.1.room rfl rfl rfl
    (same _ (beforeRow _ _ _ _ _ (PresentedWalk.scanned_arithmetic s 64 cs w)))
    (same _ (beforeRow _ _ _ _ _ (PresentedWalk.extension_arithmetic s 64 cs w)))
  · intro j n h
    exact same _ (beforeRow _ _ _ _ _ (PresentedWalk.controlField_arithmetic s 64 cs w j n h))
  · intro slot h
    exact same slot (beforeRow _ _ _ _ _ (borrow slot h))

theorem writeFields (dst : Nat) (v : Bytes) (st t : ReleaseMachine.State)
    (saved : ReleaseMachine.write dst v st=some ((),t)) : t={st with registers:=t.registers,banks:=t.banks} := by
  by_cases stack : dst=15
  · subst dst
    cases banks : st.banks with
    | nil =>
      have miss : bank 0 st=none := by simp [bank,banks]
      simp [ReleaseMachine.write,ReleaseMachine.push,bind,StateT.bind,miss] at saved
    | cons b rest =>
      rw [nativePush st v b rest banks] at saved
      split at saved <;> try contradiction
      cases saved;rfl
  · rw [nativeReg _ _ _ stack] at saved
    split at saved <;> try contradiction
    cases saved;rfl

/-- Publish a temporary to either the register file or stack zero while
retaining the complete recursive walk invariant. -/
theorem writeTemp (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (dst : Nat) (value : Bytes)
    (read : valueOf (rowTemp s 64 cs (workspace extra)) f=value) (bounded : value.length≤520)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (MountedSeed.store s extra)) :
    Option.Rel (holds i refs os)
      (eval (WalkValue.write (MountedSeed.store s extra) (rowTemp s 64 cs (workspace extra)) (by decide) dst) f)
      ((ReleaseMachine.write dst value st).map Prod.snd) := by
  let w := workspace extra
  let state := MountedSeed.store s extra
  let temp := rowTemp s 64 cs w
  have hit := WalkValue.write_source state temp (by decide) dst f st old.1.values (rowTemp_store s 64 cs w) (read ▸ bounded)
  rw [read] at hit
  cases saved : ReleaseMachine.write dst value st with
  | none => rw [saved] at hit;rw [hit];exact .none
  | some result =>
    obtain ⟨u,t⟩ := result
    cases u
    rw [saved] at hit
    obtain ⟨g,ran,rep,keep⟩ := hit
    rw [ran]
    have fit := StoreFrame.after_write_fits 64 cs dst st t value old.1.fits saved
    have fields := writeFields dst value st t saved
    have final := bankChange i refs os f g st t.registers t.banks ⟨0,by decide⟩ old borrow (fields ▸ rep) (fields ▸ fit) keep
    exact .some (fields.symm ▸ final)

end RegScript.NanoBase.MountedTrace
