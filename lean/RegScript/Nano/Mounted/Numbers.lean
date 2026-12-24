import RegScript.Nano.Mounted.Values
import RegScript.Nano.Arithmetic.Counters

set_option maxRecDepth 8192
set_option maxHeartbeats 700000
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe CursorState OperandFrame PresentedExecution TapeRefinement WalkArithmetic ReleaseMachine

private abbrev cs := RawSpend.cells
private abbrev engine (s : PresentedFrame.Shape) (extra : Nat) := PresentedWalk.arithmetic s 64 cs (workspace extra)

private theorem otherState (bs cs : Nat) (stack : 0<bs) (st : ReleaseMachine.State) (g : Frame (MeteredCall.Size bs cs false)) :
    let t := (MeteredCall.observe false bs cs stack st g).2
    t.remaining<2^32 ∧ t.stream=st.stream ∧ t.cache=st.cache ∧ t.curve=st.curve := ⟨UInt32.toNat_lt _,rfl,rfl,rfl⟩

/-- Raw numeric policy execution, including the optional high word,
preserves the full recursive release-machine trace relation. -/
theorem arithmetic (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (host : Host) (k h : UInt8) (supported : handles k.toNat) (pc len : Nat) (ops : TapeWalk.Handlers (M s extra))
    (start : holds i refs os f st) (positioned : Positioned (ports s extra) origin pc remaining os f)
    (header : h.toNat/16=11) (width : len=if k=32 then 5 else 4)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (engine s extra)) :
    Option.Rel (holds i refs os)
      (ControlBranch.eval ((PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops).policy h k pc len) f)
      (sourceOrdinary host os pc h (k::operands (decoded (PresentedWalk.wire s) h k pc ((MountedSeed.scan s extra).get f)) []) st) := by
  let w := workspace extra
  let src := MountedSeed.scan s extra
  let block := engine s extra
  let t := {st with code:=[]}
  have current := ready i refs os f st start positioned
  have cleared : Ready 64 cs ((machine block).get f) t os.head? :=
    ⟨ArithmeticCall.preservedStore current.store t rfl rfl,current.counters,current.ordinal⟩
  have apart : before src ((machine block).inside (StoreFrame.argumentLayout 64 cs)) := by
    intro j;change (((MountedSeed.store s extra).localPin (src.pin j)).bind _)=none
    rw [PresentedWalk.scanned_store s 64 cs w j];rfl
  rw [←PresentedWalk.sourceArithmetic s 64 cs w (by decide) ops h k supported pc len f host st os header width current start.1.room]
  delta PresentedWalk.arms
  simp only [if_pos supported,ControlBranch.eval]
  cases ran : run (WalkArithmetic.body src (PresentedWalk.wire s) block (by decide) h k pc len) f with
  | none => exact .none
  | some g =>
    let next := (MeteredCall.observe false 64 cs (by decide) t (block.get g)).2
    have stored := complete_store src (PresentedWalk.wire s) block (by decide) h k pc len f g t os.head? apart cleared start.1.fits ran
    have count := mounted_counters src (PresentedWalk.wire s) block (by decide) h k pc len f g t os.head? apart cleared start.1.room ran
    have counters : ExecMeter.unpack (bits ((PresentedWalk.counters s 64 cs w).get g))=ExecMeter.ofState next := by
      change ExecMeter.unpack (bits (((machine block).inside (StoreFrame.counters 64 cs)).get g))=_
      rw [Layout.inside_get];exact count
    have keep {n : Nat} (p : Layout n (M s extra)) (outside : before p block) : p.get g=p.get f :=
      funext fun j => preserves_block src (PresentedWalk.wire s) block (by decide) h k pc len f g apart ran _ (outside j)
    have obs := otherState 64 cs (by decide) t (block.get g)
    exact .some (dataEffect s extra i refs os f g st next start
      (start.1.ages.keep (mounted_ages src (PresentedWalk.wire s) block (by decide) h k pc len f g apart ran)) rfl
      stored.1 stored.2 counters obs.1 obs.2.1 obs.2.2.1 obs.2.2.2
      (keep _ (PresentedWalk.scanned_arithmetic s 64 cs w)) (keep _ (PresentedWalk.extension_arithmetic s 64 cs w))
      (fun j n bound => keep _ (PresentedWalk.controlField_arithmetic s 64 cs w j n bound)) (fun slot used => keep slot (borrow slot used)))

end RegScript.NanoBase.MountedTrace
