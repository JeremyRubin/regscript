import RegScript.Nano.Program.PortProgram
import RegScript.Nano.Operand.Pair
import RegScript.Nano.Values.ValueALU
import RegScript.Nano.Operand.Write

namespace RegScript.NanoBase.OperandFrame
open Std.Tactic.BVDecide CandidateProbe PortProgram

structure ALUPins (n : Nat) where
  op : BytePins n
  sx : BytePins n
  sy : BytePins n
  x : RowPins n
  y : RowPins n

private def ports (p : ALUPins n) : Lean.RArray (Port n) :=
  .branch 3 (.branch 2 (.branch 1 (.leaf ⟨8,p.op⟩) (.leaf ⟨8,p.sx⟩)) (.leaf ⟨8,p.sy⟩))
    (.branch 4 (.leaf ⟨Width,p.x⟩) (.leaf ⟨Width,p.y⟩))

abbrev PacketWidth := 1+(1+(Width+Width))
private def expression (nx ny : Nat) :=
  ValueALU.instruction nx ny (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

def compute (nx ny : Nat) (p : ALUPins n) (src : Layout n frame)
    (scratch : Layout (ValueALU.circuit nx ny).size frame) (out : Layout PacketWidth frame) : Body frame :=
  (ValueALU.circuit nx ny).call src scratch out (wire (ports p))

def row (f : Frame n) (r : RowPins n) := ValueProgram.read (bits fun i => f (r i))

theorem compute_eq (nx ny : Nat) (p : ALUPins n) (src : Layout n frame)
    (scratch : Layout (ValueALU.circuit nx ny).size frame) (out : Layout PacketWidth frame)
    (f : Frame frame) (hx : ValueNumber.Sufficient nx (octet (src.get f) p.sx) (row (src.get f) p.x))
    (hy : ValueNumber.Sufficient ny (octet (src.get f) p.sy) (row (src.get f) p.y))
    (apart : before src scratch) (off : before scratch out) :
    ∃ g, run (compute nx ny p src scratch out) f = some g ∧
      ValueALU.packet (bits (out.get g)) = ValueALU.reference
        (octet (src.get f) p.op) (octet (src.get f) p.sx) (octet (src.get f) p.sy)
        (row (src.get f) p.x) (row (src.get f) p.y) ∧
      ∀ j, out.localPin j = none → scratch.localPin j = none → g j = f j := by
  let a := assign (src.get f) (ports p)
  obtain ⟨g,ran,observed,rest⟩ := Circuit.call_eq (expression nx ny) src scratch out
    (wire (ports p)) f a apart off (wire_eq _ _)
  refine ⟨g,ran,?_,rest⟩
  have eq : bits (out.get g) = (expression nx ny).eval a := by
    exact BitVec.eq_of_getLsbD_eq fun i hi => (bits_at _ ⟨i,hi⟩).trans (observed ⟨i,hi⟩)
  rw [eq]
  exact ValueALU.instruction_eq nx ny (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) a hx hy

theorem compute_live (nx ny : Nat) (p : ALUPins n) (src : Layout n frame)
    (scratch : Layout (ValueALU.circuit nx ny).size frame) (out : Layout PacketWidth frame)
    (f g : Frame frame) (apart : before src scratch) (off : before scratch out)
    (ran : run (compute nx ny p src scratch out) f=some g) : ValueALU.livePacket (bits (out.get g)) := by
  let a := assign (src.get f) (ports p)
  obtain ⟨u,step,observed,_⟩ := Circuit.call_eq (expression nx ny) src scratch out
    (wire (ports p)) f a apart off (wire_eq _ _)
  change run (compute nx ny p src scratch out) f=some u at step
  have agreed : u=g := Option.some.inj (step.symm.trans ran)
  subst g
  have packet : bits (out.get u)=(expression nx ny).eval a := BitVec.eq_of_getLsbD_eq
    (fun i hi => (bits_at _ ⟨i,hi⟩).trans (observed ⟨i,hi⟩))
  rw [packet]
  apply ValueALU.instruction_live

end RegScript.NanoBase.OperandFrame
