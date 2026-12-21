import RegScript.Nano.Arithmetic.WindowStore
import RegScript.Nano.Program.FramedArithmeticStore

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MeteredCall
open ArithmeticCall OperandFrame MeteredArithmetic CandidateProbe ReleaseMachine

private theorem counterView (bs cs : Nat) (f : Frame (FrameSize bs cs)) :
    initialCounters (StoreFrame.counterResult bs cs) f =
      ExecMeter.unpack (bits ((StoreFrame.counters bs cs).get (ArithmeticFrame.state.get f))) := rfl

private theorem chargedCounters (bs cs : Nat) (enter : Bool) (st : State) (f g : Frame (Size bs cs enter))
    (old : initialCounters (StoreFrame.counterResult bs cs) (caller.get f)=ExecMeter.ofState st)
    (bound : st.remaining<2^32) (paid : run (charge enter (StoreFrame.counterResult bs cs)) f=some g) :
    readCounters bs cs g=ExecMeter.ofState (recover enter st (readCounters bs cs g)) := by
  have receipt := charge_eq enter (StoreFrame.counterResult bs cs) f
  rw [old,ArithmeticCharge.expected_state _ _ _ _ _ bound,paid,Option.map_some] at receipt
  obtain ⟨t,accepted,eq⟩ := Option.map_eq_some_iff.mp receipt.symm
  change ExecMeter.ofState t=readCounters bs cs g at eq
  rw [←eq,recover_paid _ _ _ _ _ _ bound accepted]

theorem window_counters (bs cs : Nat) (short : 8≤bs) (enter : Bool) (st : State) (f g : Frame (Size bs cs enter))
    (old : ExecMeter.unpack (bits ((StoreFrame.counters bs cs).get (ArithmeticFrame.state.get (caller.get f))))=ExecMeter.ofState st)
    (bound : st.remaining<2^32) (ran : run (window bs cs short enter) f=some g) :
    readCounters bs cs g=ExecMeter.ofState (observe enter bs cs (by omega) st g).2 := by
  rw [window,run_eq] at ran
  simp only [bind,Option.bind_eq_some_iff] at ran
  obtain ⟨computed,alu,charged,paid,final,published,last⟩ := ran
  change some (caller.put charged final)=some g at last
  cases Option.some.inj last
  have captured := captures bs cs short (caller.get f)
  rw [alu,Option.map_some] at captured
  have original : ArithmeticFrame.state.get computed=ArithmeticFrame.state.get (caller.get f) := retained _ _ _ captured
  have first : initialCounters (StoreFrame.counterResult bs cs) (caller.get (caller.put f computed))=ExecMeter.ofState st := by
    rw [Layout.get_put,counterView,original]
    exact old
  have count := chargedCounters bs cs enter st (caller.put f computed) charged first bound paid
  have same := after_publish bs cs (by omega) charged final published
  change readCounters bs cs (caller.put charged final)=ExecMeter.ofState (recover enter st (readCounters bs cs (caller.put charged final)))
  rw [same];exact count

end RegScript.NanoBase.MeteredCall

namespace RegScript.NanoBase.WalkArithmetic
open OperandFrame CandidateProbe ReleaseMachine

theorem mounted_counters (src : Layout n m) (wire : UlebSelect.BytePins n) (block : Layout (MeteredCall.Size bs cs false) m)
    (short : 8≤bs) (h k : UInt8) (pc len : Nat) (f g : Frame m) (st : State) (ord : Option Nat)
    (away : before src ((machine block).inside (StoreFrame.argumentLayout bs cs))) (old : Ready bs cs ((machine block).get f) st ord)
    (bound : st.remaining<2^32) (ran : run (body src wire block short h k pc len) f=some g) :
    ExecMeter.unpack (bits ((StoreFrame.counters bs cs).get ((machine block).get g)))=
      ExecMeter.ofState (MeteredCall.observe false bs cs (by omega) st (block.get g)).2 := by
  obtain ⟨t,u,load,done_,rfl⟩ := executed src wire block short h k pc len f g ran
  have ready := (loaded src wire block h k pc f t st ord away old load).1.counters
  simp only [machine,Layout.inside_get,Layout.get_put] at ready ⊢
  exact (MeteredCall.counter_bits bs cs u).symm.trans (MeteredCall.window_counters bs cs short false st (block.get t) u ready bound done_)

theorem preserves_block (src : Layout n m) (wire : UlebSelect.BytePins n) (block : Layout (MeteredCall.Size bs cs false) m)
    (short : 8≤bs) (h k : UInt8) (pc len : Nat) (f g : Frame m)
    (away : before src ((machine block).inside (StoreFrame.argumentLayout bs cs)))
    (ran : run (body src wire block short h k pc len) f=some g) (j : Fin m) (far : block.localPin j=none) : g j=f j := by
  obtain ⟨t,u,load,_,rfl⟩ := executed src wire block short h k pc len f g ran
  rw [Layout.put,far]
  rw [prepare_eq src wire block h k pc f away] at load
  cases Option.some.inj load
  simp [Layout.put,machine,Layout.inside,far]

end RegScript.NanoBase.WalkArithmetic
