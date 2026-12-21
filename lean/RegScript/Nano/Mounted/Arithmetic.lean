import RegScript.Nano.Mounted.Arguments
import RegScript.Nano.Meter.MeteredWindow

set_option maxRecDepth 8192

namespace RegScript.NanoBase.WalkArithmetic
open ArithmeticCall OperandFrame CandidateProbe ReleaseMachine

private theorem linked (block : Layout n m) (code : Body n) (f : Frame m) (obs : Frame n → α) :
    (run (block.link code) f).map (fun g => obs (block.get g))=(run code (block.get f)).map obs := by
  rw [Layout.link_eq,Option.map_map]
  congr 1;funext g;simp

def admitted (wire : UlebSelect.BytePins n) (f : Frame n) (k : UInt8) (pc len : Nat) : Prop :=
  if k=32 then len=5 ∧ ∀ j : Fin 8,4≤j.val → f (wire (pc+2) j)=false else len=4

instance (wire : UlebSelect.BytePins n) (f : Frame n) (k : UInt8) (pc len : Nat) : Decidable (admitted wire f k pc len) :=
  by unfold admitted;split <;> infer_instance

private theorem counterView (bs cs : Nat) (x : Frame (FrameSize bs cs)) :
    MeteredArithmetic.initialCounters (StoreFrame.counterResult bs cs) x =
    ExecMeter.unpack (bits ((StoreFrame.counters bs cs).get (ArithmeticFrame.state.get x))) := rfl

/-- Read both selectors, MUL's extra destination, and the low-nibble
destination directly from the program frame. Run the selected scalar
instruction over its existing caller and observe its release state. -/
theorem mounted (src : Layout n m) (wire : UlebSelect.BytePins n) (block : Layout (MeteredCall.Size bs cs false) m)
    (short : 8≤bs) (h k : UInt8) (pc len : Nat) (f : Frame m) (st : State) (ord : Option Nat) (tail : Bytes)
    (away : before src ((machine block).inside (StoreFrame.argumentLayout bs cs)))
    (current : Ready bs cs ((machine block).get f) st ord) (bound : st.remaining<2^32)
    (bytes : st.code=(decoded wire h k pc (src.get f)).sx::(decoded wire h k pc (src.get f)).sy::tail) :
    let a := decoded wire h k pc (src.get f)
    (run (body src wire block short h k pc len) f).map
      (fun g => MeteredCall.observe false bs cs (by omega) {st with code:=tail} (block.get g)) =
      if admitted wire (src.get f) k pc len then
        (debit (decide (a.op=32)).toNat st).bind (fun q => Opcode.stage (effects ord) a.op a.dst.toNat a.upper.toNat q.2)
      else none := by
  let a := decoded wire h k pc (src.get f)
  let obs := MeteredCall.observe false bs cs (by omega) {st with code:=tail}
  let step := (prepare src wire block h k pc).seq (block.link (MeteredCall.window bs cs short false))
  let rhs := (debit (decide (a.op=32)).toNat st).bind (fun q => Opcode.stage (effects ord) a.op a.dst.toNat a.upper.toNat q.2)
  have ready : (run step f).map (fun g => obs (block.get g))=rhs := by
    let md := (machine block).inside (StoreFrame.argumentLayout bs cs)
    let data := fun i => (lane wire h k pc i).read (src.get f)
    let next := md.put f data
    have preparation : run (prepare src wire block h k pc) f=some next := prepare_eq src wire block h k pc f away
    have eq := loaded src wire block h k pc f next st ord away current preparation
    rw [show run step f=(run (prepare src wire block h k pc) f).bind (run (block.link (MeteredCall.window bs cs short false))) from rfl,
      preparation,Option.bind_some,linked]
    have anchor : (machine block).get next=ArithmeticFrame.state.get (MeteredArithmetic.caller.get (block.get next)) := by
      simp only [machine,Layout.inside_get]
    have store := eq.1.store
    have counters := eq.1.counters
    have ordValue := eq.1.ordinal
    have bytesIn := eq.2
    rw [anchor] at store counters ordValue bytesIn
    apply MeteredCall.liveStage bs cs short st (block.get next) a ord tail store _ bytesIn ordValue bound bytes
    rw [counterView];exact counters
  change (run (body src wire block short h k pc len) f).map (fun g => obs (block.get g)) =
    if admitted wire (src.get f) k pc len then rhs else none
  by_cases mul : k=32
  · subst k
    by_cases width : len=5
    · simp only [body,if_true,width,upper_eq,admitted,true_and]
      change (if ∀ j : Fin 8,4≤j.val → src.get f (wire (pc+2) j)=false then run step f else none).map _ = _
      split <;> first | exact ready | rfl
    · simp [body,width,admitted,run]
  · by_cases width : len=4
    · simpa only [body,mul,if_false,width,if_true,admitted] using ready
    · simp [body,mul,width,admitted,run]

end RegScript.NanoBase.WalkArithmetic
